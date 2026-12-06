// Independent C++ Bitmask Exhaustive Verifier for C(28, 13, 4) <= 53
// Author: Shlok (l4rp7)
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const int V = 28, K = 13;
    std::string path = (argc > 1) ? argv[1] : "C_28_13_4_B53_blocks.txt";
    std::ifstream fin(path);
    if (!fin) { std::fprintf(stderr, "Cannot open %s\n", path.c_str()); return 1; }
    std::vector<uint32_t> masks;
    std::set<uint32_t> uniq;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        int x;
        uint32_t m = 0;
        int cnt = 0;
        while (iss >> x) {
            if (x < 1 || x > V) { std::fprintf(stderr, "Out of range: %d\n", x); return 2; }
            uint32_t bit = 1u << (x - 1);
            if (m & bit) { std::fprintf(stderr, "Duplicate point in block\n"); return 3; }
            m |= bit;
            ++cnt;
        }
        if (cnt == 0) continue;
        if (cnt != K) { std::fprintf(stderr, "Wrong block size: %d\n", cnt); return 4; }
        if (!uniq.insert(m).second) { std::fprintf(stderr, "Duplicate block\n"); return 5; }
        masks.push_back(m);
    }
    int total = 0, uncovered = 0;
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b)
            for (int c = b + 1; c < V; ++c)
                for (int d = c + 1; d < V; ++d) {
                    ++total;
                    uint32_t q = (1u << a) | (1u << b) | (1u << c) | (1u << d);
                    bool ok = false;
                    for (uint32_t m : masks) {
                        if ((m & q) == q) { ok = true; break; }
                    }
                    if (!ok) ++uncovered;
                }
    std::printf("C++ BITMASK VERIFIER: B=%zu blocks, checked %d 4-subsets, uncovered=%d -> %s\n",
                masks.size(), total, uncovered, (uncovered == 0 && masks.size() == 53) ? "PASS" : "FAIL");
    return (uncovered == 0 && masks.size() == 53) ? 0 : 6;
}
