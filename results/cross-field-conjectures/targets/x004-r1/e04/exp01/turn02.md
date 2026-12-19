```python
import os
import shutil
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

using U = uint64_t;
struct State {
    U p, q;
    bool operator==(const State& s) const { return p == s.p && q == s.q; }
};
struct Hash {
    size_t operator()(State s) const {
        U x = s.p * 0x9e3779b97f4a7c15ULL + s.q;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        return x ^ (x >> 27);
    }
};
int m, truth[16], lowmask, split;
unsigned cv[2][256];
std::unordered_map<State,int,Hash> memo;
std::vector<std::pair<int,int>> path;
U vertices, edges;
int largest, longest;

U pack(const int *r) {
    U w = 0;
    for (int k=m-1; k>=0; --k) w = (w<<4) | r[k];
    return w;
}

unsigned rr(State s) {
    U w[] = {s.p,s.q};
    unsigned taken=0, first=0;
    for (int t=0; t<m; ++t) {
        U &z=w[t&1];
        unsigned b;
        while ((b=1u<<(z&15)) & taken) z >>= 4;
        z >>= 4;
        taken |= b;
        if (!(t&1)) first |= b;
    }
    return first;
}

bool possible(unsigned old, unsigned now, int i) {
    unsigned gain=now&~old, loss=old&~now;
    if (i) {
        std::swap(gain,loss);
        gain=cv[0][gain&lowmask] | cv[1][gain>>split];
        loss=cv[0][loss&lowmask] | cv[1][loss>>split];
    }
    while (gain) {
        if ((gain&-gain) < (loss&-loss)) return true;
        gain &= gain-1;
        loss &= loss-1;
    }
    return false;
}

int dfs(State s) {
    auto entry=memo.emplace(s,-1-int(path.size()));
    int &height=entry.first->second;
    if (!entry.second) {
        if (height>=0) return height;
        std::cout << "LOOP m=" << m << " truth2:";
        for (int j=0; j<m; ++j) std::cout << ' ' << truth[j];
        std::cout << " repeat_index=" << -1-height << " moves(agent,cut), one-based:";
        for (auto [i,j]:path) std::cout << " (" << i+1 << ',' << j+1 << ')';
        std::cout << std::endl;
        std::exit(0);
    }

    struct Cut { int i,j; U delta; };
    Cut cuts[16];
    int nc=0, pos[2]={};
    U w[]={s.p,s.q};
    unsigned taken=0, old=0;
    for (int t=0; t<m; ++t) {
        int i=t&1;
        while (taken & (1u<<(w[i]&15))) { w[i] >>= 4; ++pos[i]; }
        unsigned x=w[i]&15, bx=1u<<x;
        if (pos[i]+1<m) {
            unsigned y=(w[i]>>4)&15;
            if (!(taken & (1u<<y))) {
                U z=w[1-i];
                while (taken & (1u<<(z&15))) z >>= 4;
                // If the opponent's favorite is neither x nor y, she
                // takes it in both plays, then the mover gets the other
                // of x,y. The bundles and remaining sets coincide.
                if ((z&15)==x || (z&15)==y)
                    cuts[nc++]={i,pos[i],(U(x^y)*17)<<(4*pos[i])};
            }
        }
        w[i] >>= 4;
        ++pos[i];
        taken |= bx;
        if (!i) old |= bx;
    }

    int h=0;
    for (int k=0; k<nc; ++k) {
        auto [i,j,d]=cuts[k];
        State v=s;
        (i?v.q:v.p) ^= d;
        if (!possible(old,rr(v),i)) continue;
        ++edges;
        path.emplace_back(i,j);
        h=std::max(h,1+dfs(v));
        path.pop_back();
    }
    return height=h;
}

int main() {
    auto start=std::chrono::steady_clock::now();
    for (m=8; m<=10; ++m) {
        vertices=edges=0; largest=longest=0;
        split=m/2; lowmask=(1<<split)-1;
        for (int j=0; j<m; ++j) truth[j]=j;
        U identity=pack(truth), count=0;
        do {
            unsigned rankbit[16];
            for (int j=0; j<m; ++j) rankbit[truth[j]]=1u<<j;
            for (int k=0; k<2; ++k) {
                int n=k?m-split:split;
                for (int z=1; z<(1<<n); ++z)
                    cv[k][z]=cv[k][z&(z-1)]|rankbit[k*split+__builtin_ctz(unsigned(z))];
            }
            memo.clear();
            longest=std::max(longest,dfs({identity,pack(truth)}));
            vertices+=memo.size();
            largest=std::max(largest,int(memo.size()));
            ++count;
            if (count%10000==0 &&
                std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>255) {
                std::cout << "TIME-CAPPED ";
                break;
            }
        } while (std::next_permutation(truth,truth+m));
        std::cout << "m=" << m << " lex_roots=" << count << " V=" << vertices
                  << " E=" << edges << " largest=" << largest << " longest=" << longest
                  << " loops=0 elapsed="
                  << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
                  << std::endl;
        if (m==8 && (count!=40320 || vertices!=267986 || edges!=291409 || longest!=26))
            return 2;
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("No native compiler available.")
else:
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "masked_core")
        subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        subprocess.run([exe], check=True)
```
