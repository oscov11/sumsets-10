// Alternate between least and greatest unused member. Track frequencies
// of pair sums rather than a bit set. Emit every row above a lower cutoff.
#include <cstdio>
#include <initializer_list>

int a[10], freq[111];
int cutoff;

void extend(int lo, int hi, int m, int score) {
    // Each remaining unordered pair adds at most one new sum.
    if (score + 55 - m*(m+1)/2 < cutoff) return;
    if (m == 10) {
        std::printf("X %d", score);
        // Emit in increasing order without changing the recursive state.
        for (int i : {0,2,4,6,8,9,7,5,3,1}) std::printf(" %d", a[i]);
        std::puts("");
        return;
    }
    const int room = 9-m;
    // Leave room for all subsequent choices on the correct side.
    const int start = (m % 2 == 0 ? lo : lo+room);
    const int stop  = (m % 2 == 0 ? hi-room : hi);
    for (int v=start; v<=stop; ++v) {
        a[m] = v;
        int next = score;
        for (int j=0; j<=m; ++j) if (++freq[v+a[j]] == 1) ++next;
        if (m % 2 == 0) extend(v+1, hi, m+1, next);
        else            extend(lo, v-1, m+1, next);
        for (int j=0; j<=m; ++j) --freq[v+a[j]];
    }
}

int main() {
    a[0] = 1;
    freq[2] = 1;
    for (int d=10; d<=55; ++d) {
        a[1] = d;
        cutoff = (d <= 39 ? 51 : d <= 46 ? 52 : d <= 50 ? 53 : 54);
        freq[1+d] = freq[2*d] = 1;
        extend(2, d-1, 2, 3);
        freq[1+d] = freq[2*d] = 0;
    }
}
