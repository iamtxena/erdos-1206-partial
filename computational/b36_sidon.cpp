// B36: census-free direct cube-Sidon check. Slabs of S=a^3+b^3 (a<=b), balanced in S^(2/3);
// per slab collect sums by per-a contiguous b-ranges, sort, detect duplicates. Asserts pair count = n(n+1)/2.
// Usage: b36_sidon WITNESS [threads] [slabs]
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>
using u64 = unsigned long long;
int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "r"); std::vector<u64> A; long x;
  while (fscanf(f, "%ld", &x) == 1) A.push_back(x);
  std::sort(A.begin(), A.end()); assert(std::adjacent_find(A.begin(), A.end()) == A.end() && A[0] >= 1);
  int T = argc > 2 ? atoi(argv[2]) : 12; long K = argc > 3 ? atol(argv[3]) : 20000;
  size_t n = A.size(); std::vector<u64> C(n); for (size_t i = 0; i < n; i++) C[i] = A[i] * A[i] * A[i];
  long double Smax = 2.0L * C.back() + 1;
  std::vector<u64> edge(K + 1); edge[0] = 0; edge[K] = 2 * C.back() + 1;
  for (long k = 1; k < K; k++) edge[k] = (u64)(Smax * powl((long double)k / K, 1.5L));
  std::atomic<long> next{0}; std::atomic<u64> pairs{0}, dups{0};
  auto work = [&]() {
    std::vector<u64> buf;
    for (long k; (k = next++) < K;) {
      u64 lo = edge[k], hi = edge[k + 1]; buf.clear();
      for (size_t i = 0; i < n && C[i] < hi; i++) {   // b>=a: need C[j] in [max(lo-C[i],C[i]), hi-C[i])
        u64 l = lo > C[i] ? lo - C[i] : 0; if (l < C[i]) l = C[i];
        u64 h = hi - C[i]; if (l >= h) { if (2 * C[i] >= hi) break; continue; }
        auto j = std::lower_bound(C.begin() + i, C.end(), l);
        for (; j != C.end() && *j < h; ++j) buf.push_back(C[i] + *j);
      }
      std::sort(buf.begin(), buf.end());
      u64 d = 0; for (size_t t = 1; t < buf.size(); t++) if (buf[t] == buf[t - 1]) d++;
      pairs += buf.size(); dups += d;
    }
  };
  std::vector<std::thread> th; for (int t = 0; t < T; t++) th.emplace_back(work); for (auto& t : th) t.join();
  u64 expect = (u64)n * (n + 1) / 2;
  printf("%s n=%zu max=%llu pairs=%llu expected=%llu duplicates=%llu %s\n", argv[1], n, A.back(), (u64)pairs, expect,
         (u64)dups, (pairs == expect && dups == 0) ? "SIDON" : "FAIL");
}
