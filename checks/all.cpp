// Exhaust every ten-subset with min 1 and max <= 55, without score pruning.
// A set and its sumset fit in 64 and 128 bits respectively.
#include <cstdint>
#include <cstdio>

using Word = std::uint64_t;
using Mask = __uint128_t;
static Word hist[56][56];
static int x[10] = {1};

template<int M>
void visit(Word elements, Mask sums) {
    // M elements have been chosen. Reserve space for all remaining choices.
    for (int j = x[M-1] + 1; j <= 55 - (9-M); ++j) {
        x[M] = j;
        const Word next = elements | (Word(1) << j);
        // Adds j + t for every t in the enlarged set, including j.
        const Mask now = sums | (Mask(next) << j);
        if constexpr (M < 9) {
            visit<M+1>(next, now);
        } else {
            const int score = __builtin_popcountll(Word(now))
                            + __builtin_popcountll(Word(now >> 64));
            ++hist[j][score];
            if (score >= (j <= 39 ? 51 : j <= 46 ? 52 : j <= 50 ? 53 : 54)) {
                std::printf("X %d", score);
                for (int v : x) std::printf(" %d", v);
                std::puts("");
            }
        }
    }
}

int main() {
    visit<1>(Word(1) << 1, Mask(1) << 2);
    for (int j=10; j<=55; ++j)
        for (int s=0; s<=55; ++s)
            if (hist[j][s]) std::printf("H %d %d %llu\n", j, s,
                static_cast<unsigned long long>(hist[j][s]));
}
