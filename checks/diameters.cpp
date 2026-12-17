// Minimum diameters for exactly d losses, 4 <= k <= 10, 0 <= d <= 3.
// Normalize the minimum to 0. No precomputed optimal bounds are input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

constexpr int limit = 55;
constexpr int maxLoss = 3;
using Marks = std::array<int, 10>;

struct Record {
    int diameter = limit+1;
    std::uint64_t count = 0;
    Marks example{};
};

struct Search {
    int k;
    Marks x{};                     // zero-initialized first mark
    int freq[2*limit+1] = {1};     // 0+0 has been counted
    Record best[maxLoss+1];

    void visit(int m, int loss) {
        if (loss > maxLoss) return;
        if (m == k) {
            Record& b = best[loss];
            if (x[m-1] < b.diameter) b = {x[m-1], 0, x};
            if (x[m-1] == b.diameter) ++b.count;
            return;
        }
        // Every completion has final loss in [loss,maxLoss] or is irrelevant.
        // Ties must be retained for the exact counts.
        int cap = 0;
        for (int d=loss; d<=maxLoss; ++d)
            cap = std::max(cap, best[d].diameter);
        cap = std::min(cap, limit);
        for (int j=x[m-1]+1; j<=cap-(k-m-1); ++j) {
            x[m] = j;
            int next = loss;
            for (int i=0; i<=m; ++i) if (++freq[j+x[i]] > 1) ++next;
            visit(m+1, next);
            for (int i=0; i<=m; ++i) --freq[j+x[i]];
        }
    }
};

int main() {
    for (int k=4; k<=10; ++k) {
        Search s{};
        s.k = k;
        s.visit(1,0);
        for (int d=0; d<=maxLoss; ++d) {
            const Record& b = s.best[d];
            if (b.count == 0) return 1;   // never infer an optimum from a cutoff
            std::cout << k << ' ' << d << ' ' << b.diameter << ' ' << b.count;
            for (int i=0; i<k; ++i) std::cout << ' ' << b.example[i];
            std::cout << '\n';
        }
    }
}
