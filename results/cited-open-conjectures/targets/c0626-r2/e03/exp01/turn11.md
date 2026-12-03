```python
from itertools import product
from functools import lru_cache
from pathlib import Path
import subprocess, tempfile

# Independent of the SAT solver: certify all 36 distinct-site direction pairs
# using an integer dominance transform on the first eight population coordinates.
def rows(a,L):
    out=[]
    for s,t,u in product(range(min(L,18)+1),repeat=3):
        r=L-s-t-u
        if not 0<=r<=27 or (s+u)%8 or (t+u)%8: continue
        for c in range(max(0,r-18),min(9,r)+1):
            for b in range(max(0,r-c-9),min(9,r-c)+1):
                for d in range(max(0,s-9),min(9,s)+1):
                    for e in range(max(0,t-9),min(9,t)+1):
                        lo=max(0,u-9)
                        for g in range(lo+(-b-a*c-d-e-lo)%8,min(9,u)+1,8):
                            out.append((r-b-c,b,c,s-d,d,t-e,e,u-g,g))
    return out

X=[[sum(1<<d for d in range(4) if any((v>>i)&(w>>(d^i))&1 for i in range(4)))
    for w in range(16)] for v in range(16)]
def pile(h,E,b):
    f=[1]+[0]*10
    for t in [b]*h+[b^d for d in (1,2,3) if E>>(d-1)&1]:
        for j in range(10,0,-1): f[j]|=X[f[j-1]][1<<t]
    return f
P=[(h+E.bit_count(),[pile(h,E,b) for b in range(4)])
   for h in range(8) for E in range(8) if (h or not E) and not pile(h,E,0)[8]&1]
assert max(n for n,fs in P)==9
assert all(f[k]==15 for n,fs in P if n==9 for f in fs for k in range(2,8))
threshold={h:1+max(n for n,fs in P if not fs[0][h]&1) for h in (2,4,6,8)}

def basic(a,r8,allrows):
    mixed=[q[:3] for q in r8 if not any(q[3:]) and max(q)<8]
    ok=set()
    # An affine tag shift depending on x mod 2 sets base tags at x=0,1 to zero.
    for n,fs in P:
        for m,gs in P:
            deps=[(k,X[fs[0][i]][gs[0][j]]) for i,j,k in mixed]
            for k,hs in P:
                if (n,m,k) not in ok and any(not any(v&f[j] for j,v in deps) for f in hs):
                    ok.add((n,m,k))
    assert all(tuple(x-int(l==j) for l,x in enumerate(q)) in ok
               for q in ok for j in range(3) if q[j])
    bad={q+(0,)*6 for q in product(range(10),repeat=3) if q not in ok}
    for w in allrows:
        if all(not h or threshold.get(h,10)<=9 for h in w):
            bad.add(tuple(threshold.get(h,0) for h in w))
        for i,h in enumerate(w):
            if 2<=h<=7: bad.add(w[:i]+(9,)+w[i+1:])
    return bad

src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
using Row=array<int,9>;
constexpr int N=100000000;
vector<unsigned char> bound(N);
struct Pop { int idx,mask,last; };
vector<Pop> populations;
long long total;
void mark(const Row &r){
    int idx=0;
    for(int j=0;j<8;j++)idx=10*idx+r[j];
    bound[idx]=min<int>(bound[idx],r[8]);
}
void closure(){
    for(int d=1;d<N;d*=10)
        for(int p=0;p<N;p+=10*d)
            for(int j=p+d;j<p+10*d;j++)
                bound[j]=min(bound[j],bound[j-d]);
}
void collect(int j,int idx,int left,int mixed){
    if(j==8){
        if(left<0||left>9)return;
        total++;
        if(left<bound[idx])populations.push_back({idx,mixed|((left>=2)<<8),left});
        return;
    }
    for(int v=max({0,left-9*(8-j),int(j==2)});v<=min(9,left);v++)
        collect(j+1,idx*10+v,left-v,mixed|((v>=2)<<j));
}
int main(){
    for(int a=2;a<=4;a++){
        int nb,nr; if(scanf("%d%d",&nb,&nr)!=2)return 2;
        fill(bound.begin(),bound.end(),10);
        Row w;
        for(int k=0;k<nb;k++){for(int &v:w)scanf("%d",&v);mark(w);}
        vector<Row> rs(nr);
        for(auto &r:rs)for(int &v:r)scanf("%d",&v);
        closure();total=0;populations.clear();collect(0,0,47,0);
        printf("a=%d threshold profiles=%lld after unconditional witnesses=%zu\n",a,total,populations.size());
        fflush(stdout);
        long long checks=0,fail=0;
        for(int i=0;i<9;i++)for(int j=i+1;j<9;j++){
            fill(bound.begin(),bound.end(),10);
            for(auto r:rs)if(r[i]>0 && r[i]<9 && r[j]>0 && r[j]<9){
                ++r[i];++r[j];mark(r);
            }
            closure();
            int mask=(1<<i)|(1<<j);
            for(auto p:populations)if((p.mask&mask)==mask){
                checks++;
                if(p.last<bound[p.idx])fail++;
            }
        }
        printf("a=%d distinct-site independent directions: 36 pairs, %lld eligible (profile,pair) checks, %lld uncovered\n",a,checks,fail);
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)/"dominance.cpp"
    exe=Path(td)/"dominance"
    p.write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p),"-o",str(exe)],check=True)
    data=[]
    for a in (2,3,4):
        r8=rows(a,8)
        rs=r8+rows(a,24)
        bs=basic(a,r8,rs)
        data.append(f"{len(bs)} {len(rs)}")
        data.extend(" ".join(map(str,r)) for rr in (bs,rs) for r in rr)
    subprocess.run([str(exe)],input="\n".join(data),text=True,check=True)
```
