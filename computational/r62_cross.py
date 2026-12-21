# R62 (Claude): independent brute force for the B61 five-row crossing (abstract model).
# Sites W (13), each gets nonempty omission mask over 4 positions; every crossing row R
# and every position p needs some w in R with p in M_w. Min sum |M_w|.
import itertools
W=[6,45,99,102,60,54,72,5,50,29,92,23,95]
ROWS=[(6,45,99,102),(60,6,54,72),(60,45,5,50),(60,99,29,92),(60,102,23,95)]
def opt(rows):
    idx={w:i for i,w in enumerate(W)}; R=[[idx[w] for w in r] for r in rows]
    best=[99]
    M=[0]*13
    def ok_partial(i):
        for r in R:
            if max(r)<=i:
                o=0
                for x in r:o|=M[x]
                if o!=15:return False
        return True
    def dfs(i,c):
        if c+(13-i)>=best[0]:return
        if i==13: best[0]=c;return
        for m in sorted(range(1,16),key=lambda m:bin(m).count('1')):
            M[i]=m
            if ok_partial(i): dfs(i+1,c+bin(m).count('1'))
        M[i]=0
    dfs(0,0); return best[0]
# order sites so rows close early
W.sort(key=lambda w:-sum(w in r for r in ROWS))
print('full system min omissions:',opt(ROWS))
for k in range(5): print('drop row',ROWS[k],'->',opt(ROWS[:k]+ROWS[k+1:]))

# Realization: W*Y, recompute all cube-sum collisions from scratch, exact max Sidon subset.
Y=[6842,8231,8249,9278]
X=sorted(w*y for w in W for y in Y); assert len(set(X))==52
from collections import defaultdict
S=defaultdict(list)
for i in range(52):
    for j in range(i,52): S[X[i]**3+X[j]**3].append((i,j))
rows=[]
for v in S.values():
    for a,b in itertools.combinations(v,2):
        r=set(a)|set(b); assert len(r)==4; rows.append(frozenset(r))
print('sites',len(X),'rows',len(rows))
# connectivity
par=list(range(52))
def F(x):
    while par[x]!=x: x=par[x]
    return x
for r in rows:
    r=list(r)
    for x in r[1:]: par[F(x)]=F(r[0])
print('components on active sites',len({F(x) for r in rows for x in r}))
# exact min hitting set (B&B with disjoint-row lower bound)
best=[99]
def lb(rs):
    used=set();k=0
    for r in sorted(rs,key=len):
        if not (r&used): used|=r;k+=1
    return k
def hs(rs,c):
    if not rs: best[0]=min(best[0],c);return
    if c+lb(rs)>=best[0]:return
    r=min(rs,key=len)
    for x in r: hs([q for q in rs if x not in q],c+1)
hs(rows,0); print('min hitting set',best[0],'f(WY)=',52-best[0])
