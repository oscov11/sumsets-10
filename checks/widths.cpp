// Second diameter check. Exhaust normalized subsets with no loss pruning.
// For k=10 only diameter 55 remains to be checked after all.cpp.
#include <cstdint>
#include <cstdio>

using Word = std::uint64_t;
using Mask = __uint128_t;
Word hist[11][56][56];

template<int K, int M>
void enumerate(int previous, Word marks, Mask sums) {
    constexpr int limit = K == 10 ? 55 : 44;
    const int start = (K == 10 && M == 9) ? 55 : previous+1;
    for (int v=start; v<=limit-(K-M-1); ++v) {
        const Word next = marks | (Word(1) << v);
        const Mask now = sums | (Mask(next) << v);
        if constexpr (M+1 == K) {
            const int score = __builtin_popcountll(Word(now))
                            + __builtin_popcountll(Word(now >> 64));
            ++hist[K][v][K*(K+1)/2 - score];
        } else {
            enumerate<K,M+1>(v, next, now);
        }
    }
}

int main() {
    // All choices include 0. For k=10, force the final element to 55.
    enumerate<4,1>(0,1,1);
    enumerate<5,1>(0,1,1);
    enumerate<6,1>(0,1,1);
    enumerate<7,1>(0,1,1);
    enumerate<8,1>(0,1,1);
    enumerate<9,1>(0,1,1);
    enumerate<10,1>(0,1,1);
    for (int k=4; k<=10; ++k)
        for (int v=k-1; v<=55; ++v)
            for (int d=0; d<=55; ++d)
                if (hist[k][v][d]) std::printf("%d %d %d %llu\n", k,v,d,
                    static_cast<unsigned long long>(hist[k][v][d]));
}
