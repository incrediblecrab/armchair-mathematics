```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Universal split test: if a high-only witness W uses t complete triples,
# any anchor A can realize W with at most 32+t removals (align identical
# copies). Try t<=15 by allowing at most one complete triple per bucket.
# Unlike closing each block separately, the two halves may cancel at their
# shared coordinates 7 and 8. Retain several guaranteed spectra per density.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned __int128;
using F=array<U,16>;
using N=uint64_t;
struct Node { F f{}; N n=0, word=0; int size=0; };
struct Edge { int a,b,l; };
using Table=array<vector<Node>,33>;
constexpr U limit=(U(1)<<69)-1;
int pc(U x){return __builtin_popcountll((N)x)+__builtin_popcountll((N)(x>>64));}
int sizef(const F& f){int n=0; for(U v:f)n+=pc(v); return n;}
int neg(int x){return (-x)&3;}
Table half(bool top,int fullcap,int cap){
    vector<Edge> tr[16];
    for(int mask=0;mask<16;mask++){
        bool used[16][16][13]{};
        for(int p=0;p<256;p++){
            int u=0,v=0,w=0,l=0,k=0; bool ok=true;
            for(int t=0;t<4;t++){
                int m=(p>>(2*t))&3;
                if(m && !(mask&(1<<t))) {ok=false;break;}
                int tag=4+t;
                u+=m*((tag>>(top?2:0))&1);
                v+=m*((tag>>1)&1);
                w+=m*((tag>>(top?0:2))&1);
                l+=m; k+=(m==3);
            }
            if(!ok || k>fullcap)continue;
            for(int h=0;h<4;h++){
                int a=neg(u)+4*h, b=((h+v)&3)+4*(w&3);
                if(!used[a][b][l]){
                    tr[mask].push_back({a,b,l}); used[a][b][l]=true;
                }
            }
        }
    }
    Table states;
    Node root;
    root.f[0]=top?U(1):U(1)<<68;
    root.n=root.size=1; states[0].push_back(root);
    for(int j=0;j<(top?8:7);j++){
        Table next;
        for(int h=0;h<=4*j;h++) for(auto &d:states[h]){
            for(int m=0;m<16;m++){
                if(!top && j==0 && (m&1))continue; // mask 4 is low
                Node z;
                z.word=d.word|((N)m<<(4*j)); z.n=d.n;
                for(auto e:tr[m]){
                    U s=d.f[e.a];
                    z.f[e.b]|=top?(s<<e.l)&limit:s>>e.l;
                }
                z.size=sizef(z.f);
                next[h+__builtin_popcount(m)].push_back(z);
            }
        }
        size_t peak=0; int coarsened=0;
        for(auto &vs:next){
            sort(vs.begin(),vs.end(),[](auto& a,auto& b){
                if(a.size!=b.size)return a.size<b.size;
                return a.f<b.f;
            });
            vector<Node> kept;
            for(auto& d:vs){
                bool covered=false;
                for(auto& rep:kept){
                    if(rep.size>d.size)continue;
                    bool sub=true;
                    for(int i=0;i<16;i++) if(rep.f[i]&~d.f[i]){sub=false;break;}
                    if(sub){rep.n+=d.n;covered=true;break;}
                }
                if(covered)continue;
                if((int)kept.size()<cap){kept.push_back(d);continue;}
                // Intersection is a rigorous lower bound for EVERY support
                // in the merged class, never an infeasibility certificate.
                coarsened++;
                int best=100000,idx=-1;
                for(int k=0;k<cap;k++){
                    auto &p=kept[k];
                    int diff=0;
                    for(int i=0;i<16 && diff<best;i++)diff+=pc(p.f[i]^d.f[i]);
                    if(diff<best){best=diff;idx=k;}
                }
                auto& p=kept[idx];
                for(int i=0;i<16;i++)p.f[i]&=d.f[i];
                p.size=sizef(p.f); p.n+=d.n;
            }
            peak=max(peak,kept.size()); vs.swap(kept);
        }
        states.swap(next);
        cout<<(top?"top":"bottom")<<" buckets="<<j+1<<" max_states="<<peak
            <<" intersection_merges="<<coarsened<<"\n";
    }
    return states;
}
int main(int argc,char** argv){
    int fullcap=atoi(argv[1]),cap=atoi(argv[2]);
    auto T=half(true,fullcap,cap), B=half(false,fullcap,cap);
    N pass=0,miss=0,mp=0;
    for(int h=0;h<=32;h++){
        int g=38-h;
        if(g<0 || g>27)continue;
        N failed=0;
        for(auto& a:T[h])for(auto& b:B[g]){
            bool ok=false;
            for(int s=0;s<16;s++)
                if(a.f[s]&b.f[neg(s>>2)+4*neg(s&3)]){ok=true;break;}
            N n=a.n*b.n;
            if(ok)pass+=n;
            else{
                failed+=n;
                if(mp++<6)cout<<"example_uncertified "<<a.word<<" "<<b.word<<"\n";
            }
        }
        miss+=failed;
        if(failed)cout<<"top_high_count="<<h<<" uncertified="<<failed<<"\n";
    }
    cout<<"TOTAL "<<pass<<" "<<miss<<" "<<mp<<"\n";
}
'''
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"join.cc"
    exe=Path(tmp)/"join"
    f.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-mpopcnt",str(f),"-o",str(exe)],check=True)
    for fullcap,cap in [(4,48),(1,48),(4,160)]:
        try:
            res=subprocess.check_output([str(exe),str(fullcap),str(cap)],text=True,timeout=82)
        except subprocess.TimeoutExpired:
            print("class refinement timed out:",fullcap,cap,flush=True)
            continue
        print("full triples allowed per bucket:",fullcap,"states/density cap:",cap)
        print(res, end="")
        p,m,_=map(int,res.splitlines()[-1].split()[1:])
        assert p+m==comb(59,38)
        print("all",p+m,"supports accounted for; proven cutoff",
              47 if fullcap==1 else 51,"on",p,flush=True)

        # A failed abstract join is not a surviving counterexample. Verify
        # its explicit representative by unrestricted indexed subset DP.
        for line in [l for l in res.splitlines() if l.startswith("example_")][:2]:
            t,b=map(int,line.split()[1:])
            H=[(4+v)<<(j-2) for j in range(2,17) for v in range(4)
               if ((t if j>=9 else b) >>
                   (4*((16-j) if j>=9 else (j-2))+v))&1]
            assert len(H)==38 and min(H)>4
            d=[1]+[0]*63
            for j in reversed(range(17)):
                for v in H*3+list(range(5)):
                    if max(0,v.bit_length()-1)!=j: continue
                    tag=(v<<2)>>j
                    pred=[sum(((((s>>(2*i))&3)-((tag>>(2-i))&1))%4)<<(2*i)
                              for i in range(3)) for s in range(64)]
                    d=[z+(d[k]<<120) for z,k in zip(d,pred)]
                d=d[::4]+[0]*48
            count=(d[0]>>(120*68))&((1<<120)-1)
            print("uncertified-class representative: indexed N68",count,
                  "tripled masks",H,"singletons 0,1,2,3,4",flush=True)
        if fullcap==1 and not m: break
```
