```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# The exhaustive lower bound is 2t+1 for t=3,...,7. Look for actual
# orders attaining it, to distinguish a one-vertex miss from a growing gap.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <random>
#include <string>
using namespace std;

using U = unsigned long long;
struct Score { int len; U count; };
void merge(Score &x, Score y) {
    if(y.len>x.len) x=y;
    else if(y.len==x.len) x.count+=y.count;
}
bool blue(int a,int b) { int d=abs(a-b); return d!=1 && d!=4; }
Score evaluate(const string &w) {
    int n=w.size();
    Score r[36]={}, best={0,0};
    for(int i=n-1;i>=0;--i) {
        Score l={1,1};
        r[i]={1,1};
        for(int j=i+1;j<n;++j) if(blue(w[i],w[j])) {
            Score old=l;
            merge(l,{r[j].len+1,r[j].count});
            merge(r[j],{old.len+1,old.count});
        }
        merge(best,l);
    }
    return best;
}
double energy(Score a) { return a.len+0.07*log(double(a.count)); }
bool better(Score a,Score b) {
    return a.len<b.len || (a.len==b.len && a.count<b.count);
}
int main() {
    mt19937 gen(422);
    uniform_real_distribution<double> unif(0,1);
    for(int t=3;t<=7;++t) {
        int n=5*t;
        string base;
        for(int x=0;x<5;++x) base+=string(t,char('0'+x));
        Score best=evaluate(base);
        string win=base;
        long long calls=0;
        for(int restart=0;restart<100 && best.len>2*t+1;++restart) {
            string w=(restart%3==0)?win:base;
            if(restart%3) shuffle(w.begin(),w.end(),gen);
            Score cur=evaluate(w);
            for(int step=0;step<14000;++step) {
                string v=w;
                int a=gen()%n,b=gen()%n;
                if(a>b) swap(a,b);
                if(a==b) continue;
                switch(gen()%6) {
                    case 0: reverse(v.begin()+a,v.begin()+b+1); break;
                    case 1: rotate(v.begin()+a,v.begin()+a+1,v.begin()+b+1); break;
                    case 2: rotate(v.begin()+a,v.begin()+b,v.begin()+b+1); break;
                    default: swap(v[a],v[b]);
                }
                if(v==w) continue;
                Score z=evaluate(v); ++calls;
                if(better(z,best)) { best=z; win=v; }
                if(best.len==2*t+1) break;
                double T=0.20*exp(-3.8*(step%3500)/3500.0);
                if(energy(z)<=energy(cur) ||
                   unif(gen)<exp((energy(cur)-energy(z))/T)) {
                    w=v; cur=z;
                }
            }
        }
        cout<<t<<" "<<win<<" "<<best.len<<" "<<best.count<<" "<<calls<<endl;
    }
}
'''
def verify(w):
    from functools import cache
    def blue(i, j):
        return (w[i] - w[j]) % 5 in (0, 2, 3)
    @cache
    def tail(i, j):
        choices = [tail(j, k) for k in range(min(i,j)+1, max(i,j)) if blue(j,k)]
        if not choices:
            return 1, 1
        m = max(h for h, c in choices)
        return 1 + m, sum(c for h, c in choices if h == m)
    starts = [tail(i,j) for i in range(len(w)) for j in range(i+1,len(w)) if blue(i,j)]
    m = max(h for h,c in starts)
    return 1+m, sum(c for h,c in starts if h == m)

with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "gap.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"), "-std=c++17",
                    "-O3", str(p / "gap.cpp"), "-o", str(p / "gap")], check=True)
    lines = subprocess.check_output([str(p / "gap")], text=True, timeout=220)
    for line in lines.splitlines():
        t, w, h, c, calls = line.split()
        t, h, c = int(t), int(h), int(c)
        assert all(w.count(str(x)) == t for x in range(5))
        assert verify(list(map(int,w))) == (h,c)
        print(f"t={t} minimum in [{2*t+1},{h}] word={w} longest={h} "
              f"number_of_longest_paths={c} evaluated_mutations={calls}")
```
