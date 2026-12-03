```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def equivalents(s):
    out = set()
    for swap in (0, 1):
        for rev in (0, 1):
            t = 0
            for b in range(9):
                c = (b ^ (2*swap)) if b < 4 else (12-b if rev else b)
                t |= ((s >> b) & 1) << c
            out.update(t ^ f for f in (0, 170, 346, 496))
    return out

classes = {s: equivalents(s) for s in range(512) if s == min(equivalents(s))}
assert len(classes) == 52 and sum(map(len, classes.values())) == 512

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=1<<24, F=N-1;
int nextset(int m) {
    int b=m&-m, t=m+b;
    return t|(((t^m)>>2)/b);
}
int act(int m,int g) {
    if(g&1) m=((m&0x555555)<<1)|((m&0xaaaaaa)>>1);
    int d=2*(g/2);
    auto rot=[d](int x){return ((x<<d)|(x>>(12-d)))&4095;};
    return rot(m&4095)|(rot(m>>12)<<12);
}
struct Half {int m,comp,w;};
int main(){
    vector<Half> halves;
    {
        vector<bool> seen(N);
        int total=0;
        for(int m=4095;m<N;m=nextset(m)) if(!seen[m]){
            int w=0, hi=0;
            for(int g=0;g<12;++g){
                int t=act(m,g);
                assert(t>=m);
                if(!seen[t]){seen[t]=true; ++w;}
                hi=max(hi,t);
            }
            halves.push_back({m,F^hi,w});
            total+=w;
        }
        assert(total==2704156);
    }
    vector<int> small;
    for(int k=2;k<=10;k+=2)
        for(int m=(1<<k)-1;m<N;m=nextset(m)) small.push_back(m);

    // A 12-set has at most 11!! = 10395 perfect matchings.
    vector<uint16_t> dp(N);
    dp[0]=1;
    int s;
    while(cin>>s){
        int adj[24]={};
        for(int p=0;p<12;++p) for(int q=p+1;q<12;++q){
            int d=(q%6-p%6+6)%6, b=-1;
            if(p/6==q/6){
                d=min(d,6-d);
                if(d!=1) b=2*(p/6)+d-2;
            }else if(d) b=3+d;
            for(int i=0;i<2;++i) for(int j=0;j<2;++j)
                if(b<0 || (i^j)==((s>>b)&1)){
                    int x=2*p+i,y=2*q+j;
                    adj[x]|=1<<y; adj[y]|=1<<x;
                }
        }
        int orb[24][24], rep[15], no=0;
        for(auto &row:orb) fill(row,row+24,-1);
        for(int x=0;x<24;++x){
            assert(__builtin_popcount((unsigned)adj[x])==14);
            for(int y=x+1;y<24;++y)
                if((adj[x]&(1<<y)) && orb[x][y]<0){
                    assert(no<15);
                    rep[no]=(1<<x)|(1<<y);
                    for(int g=0;g<12;++g){
                        int e=act(rep[no],g), u=__builtin_ctz(e), v=__builtin_ctz(e&(e-1));
                        assert(adj[u]&(1<<v));
                        orb[u][v]=orb[v][u]=no;
                    }
                    ++no;
                }
        }
        assert(no==15);
        auto count_pm=[&](int m){
            int v=__builtin_ctz(m), rest=m&(m-1), sum=0;
            for(int n=adj[v]&rest;n;n&=n-1) sum+=dp[rest^(n&-n)];
            return sum;
        };
        for(int m:small) dp[m]=count_pm(m);
        for(auto h:halves) dp[h.m]=count_pm(h.m);

        int bad=0, mis=0, reverse=0, example=0, found=0;
        array<int,15> witness{};
        for(auto h:halves){
            int m=h.m, n=dp[m], c=dp[h.comp];
            if(!n){
                bad+=h.w;
                if(c){mis+=h.w; if(!example) example=m;}
                continue;
            }
            if(!c){reverse+=h.w;continue;}
            if(found==32767) continue;
            // All forced edges lie in this one PM. For each edge xy in it,
            // dp[m without x,y] counts exactly the PMs of m containing xy.
            for(int r=m;r;){
                int x=__builtin_ctz(r), rest=r&(r-1), a=adj[x]&rest;
                while(a && !dp[rest^(a&-a)]) a&=a-1;
                assert(a);
                int y=__builtin_ctz(a), e=(1<<x)|(1<<y), o=orb[x][y];
                assert(o>=0);
                if(!witness[o] && dp[m^e]==n){
                    for(int g=0;g<12;++g) if(act(e,g)==rep[o]){
                        witness[o]=act(m,g);break;
                    }
                    assert(witness[o]);
                    found|=1<<o;
                }
                r^=e;
            }
        }
        assert(mis==reverse && (bad-mis)%2==0);
        cout<<s<<" "<<bad<<" "<<mis<<" "<<example<<" "<<found;
        for(int w:witness) cout<<" "<<w;
        cout<<"\n";
    }
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"prism_dp")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src, text=True, check=True)
    run = subprocess.run([exe], input="\n".join(map(str,classes))+"\n",
                         text=True, stdout=subprocess.PIPE, check=True)
rows = [list(map(int,l.split())) for l in run.stdout.splitlines()]
assert [r[0] for r in rows] == list(classes)

F = (1<<24)-1
def independent_check(row):
    s,bad,mis,example,found,*witness = row
    def edge(x,y):
        p,q=x//2,y//2
        if p==q: return False
        d=(q%6-p%6)%6
        if p//6==q//6:
            d=min(d,6-d)
            if d==1: return True
            b=2*(p//6)+d-2
        else:
            if not d: return True
            b=3+d
        return ((x^y)&1)==((s>>b)&1)
    def image(v,r,h):
        p,t=divmod(v,2)
        return 2*(6*(p//6)+(p%6+r)%6)+(t^h)
    edges=[(x,y) for x,y in combinations(range(24),2) if edge(x,y)]
    reps=sorted({min(tuple(sorted((image(x,r,h),image(y,r,h))))
                     for r in range(6) for h in (0,1)) for x,y in edges})
    assert len(edges)==168 and len(reps)==15
    adj=[0]*24
    for x,y in edges:
        adj[x]|=1<<y
        adj[y]|=1<<x
    @lru_cache(None)
    def pm(m):
        if not m: return 1
        x=m.bit_length()-1
        r=m^(1<<x)
        return sum(pm(r^(1<<y)) for y in range(x) if (r&adj[x])&(1<<y))
    if example:
        assert pm(example)==0 and pm(F^example)>0 and mis>0
    else:
        assert mis==0
    cert=[]
    for i,((x,y),w) in enumerate(zip(reps,witness,strict=True)):
        assert bool(w)==bool(found & (1<<i))
        if w:
            e=(1<<x)|(1<<y)
            assert w.bit_count()==12 and w&e==e
            n,c=pm(w),pm(F^w)
            assert n==pm(w^e)>0 and c>0
            cert.append(((x,y),f"{w:06x}",n,c))
    pm.cache_clear()
    return cert

joint=Counter()
certs={}
print("s mult bad_halves mismatched_unordered_pairs exact_orbit_bits(hex) count")
for row in rows:
    s,bad,mis,example,found,*ws=row
    certs[s]=independent_check(row)
    n=found.bit_count()
    joint[mis==0,n]+=len(classes[s])
    print(s,len(classes[s]),bad,mis,f"{found:04x}",n)
print("Raw signatures by (zero mismatch, #exact forcing orbits):",sorted(joint.items()))
hits=[r for r in rows if r[2]==0 and r[4]==32767]
print("HITS:",[r[0] for r in hits])
best=max(rows,key=lambda r:(r[2]==0,r[4].bit_count(),-r[2]))
for r in hits or [best]:
    print("signature",r[0],"certificates (rep, normalized half hex, P(half), P(complement)):",
          certs[r[0]])
```
