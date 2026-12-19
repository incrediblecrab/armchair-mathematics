```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
import numpy as np

# A stronger exact emptiness test: on a positive gap support, if
# h >= f+g coefficientwise in the trace-eliminated basis, a strict
# integral boundary has h >= 2. Thus every defect and every k-projection
# at h=1 is empty. Unlike domination by one margin, neither summand need
# have nonnegative gap coefficients. Test all decompositions with one
# rank-1 or corank-1 summand and complementary subset rank modulo eight.
V=[(i,j) for i in range(9) for j in range(i,9)]
ix={v:i for i,v in enumerate(V)}
op=defaultdict(list)
def edge(a,b): return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        op[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j:tri((i,j),(i+1,j+1),(i+1,j))
E=sorted(e for e,ws in op.items() if len(ws)==2)
eid={e:i for i,e in enumerate(E)}
R=np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d=op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]]+=z
tiles=((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word);i=8-L;out=[]
    def walk(s,left,d,top,m):
        j=i+s
        a,b,c=(i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in tiles:
            if bot!=word[s] or dl!=d:continue
            mm=m
            for z,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if z==2:
                    if edge(u,v) not in eid:break
                    mm|=1<<eid[edge(u,v)]
            else:
                if s==L-1:
                    if r<2:out.append((top,r,left,mm))
                else:
                    for dn,t,rr in tiles:
                        if rr==r:walk(s+1,left,dn,top+(t,),mm)
    for d in (0,1):walk(0,d,d,(),0)
    return out
@cache
def puzzles(word):
    if not word:return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|ss) for top,r,d,m in strips(word)
            for J,K,ss in puzzles(top)]
B=np.zeros((3,256,45),dtype=int)
for o,path in enumerate(([(0,i) for i in range(9)],[(i,8) for i in range(9)],
                         [(i,i) for i in range(9)])):
    for m in range(1,256):
        b=m&-m;j=b.bit_length()-1
        B[o,m]=B[o,m^b]
        B[o,m,ix[path[j+1]]]+=1
        B[o,m,ix[path[j]]]-=1
F=[];total=0
for I in range(1,255):
    sols=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        sols[J,K].append(s)
    for (J,K),ss in sols.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            assert np.array_equal(lhs,R[[i for i in range(84) if s>>i&1]].sum(axis=0))
            total+=1
        if len(ss)==1:F.append((I,J,K))
F.sort(key=lambda h:(h[0].bit_count(),h))
fi={h:k for k,h in enumerate(F)}
assert total==9011 and len(F)==8499
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
D=[sum(k*(k-1)//2 for k in Counter((m>>i).bit_count() for i in range(8)).values())
   for m in range(128)]
classes=[t for t in combinations_with_replacement(range(128),3) if
         t<=tuple(sorted(rev[m] for m in t)) and sum(D[m] for m in t)<=11]
classes.remove((5,127,127));classes.insert(0,(5,127,127))
assert len(classes)==34304
def lower(x,y,z,r):
    b=1<<(r-1);pre=b-1;post=127^(pre|b)
    old=max((x&(pre|b)).bit_count()*(y&(b|post)).bit_count(),
            (y&(pre|b)).bit_count()*(x&(b|post)).bit_count())
    u=[(t&pre).bit_count() for t in (x,y,z)]
    v=[(t&post).bit_count() for t in (x,y,z)]
    U,L=1+max(u),1+max(v)
    flat=[k for k,t in enumerate((x,y)) if not t&b]
    if not flat:return max(old,U*L)
    if len(flat)==1:
        j=flat[0]
        return max(old,U*v[j]+L*u[j]-u[j]*v[j])
    return old
prefix=[]
for o in range(3):
    for r in range(1,8):
        pre=(1<<r)-1;suf=pre<<(8-r)
        prefix.append(fi[((suf,pre,suf),(pre,suf,suf),(pre,pre,pre))[o]])
def encode(t):
    x,y,z=t
    missing=(2**21-1)^(x|(y<<7)|(rev[z]<<14))
    cert=0
    for o in range(3):
        a,b=[t[i] for i in range(3) if i!=o]
        for r in range(1,8):
            if lower(a,b,rev[t[o]],r)>=4:cert|=1<<(7*o+r-1)
    return missing,cert
rows=list(map(encode,classes))
assert sum(c.bit_count() for z,c in rows)==645389
print("Verified all",total,"puzzle identities and rebuilt",len(rows),"physical orientations.",flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using u64=uint64_t;
struct H{int a,b,c;};
const int ALL=(1<<21)-1;
int cmp7[256][256],val[256][7],sm[256];
unsigned char gt[16][256][256],lt_[16][256][256];
int main(){
    int nf,nc;cin>>nf>>nc;
    vector<H> fs(nf);vector<int> by[8];
    for(int k=0;k<nf;k++){
        auto &h=fs[k];cin>>h.a>>h.b>>h.c;by[__builtin_popcount(h.a)].push_back(k);
    }
    array<int,21> pre;for(auto&i:pre)cin>>i;
    vector<int>Z(nc),C(nc),id(1<<21,-1),states;
    for(int i=0;i<nc;i++){
        cin>>Z[i]>>C[i];
        for(int s=Z[i];;s=(s-1)&Z[i]){
            if(id[s]==-1){id[s]=-2;states.push_back(s);}
            if(!s)break;
        }
    }
    sort(states.begin(),states.end());
    int ns=states.size();
    for(int i=0;i<ns;i++)id[states[i]]=i;
    vector<int> ends(ns+1),par,ci(nc);
    for(int i=0;i<ns;i++){
        for(int t=states[i];t;t&=t-1)par.push_back(id[states[i]^(t&-t)]);
        ends[i+1]=par.size();
    }
    for(int i=0;i<nc;i++)ci[i]=id[Z[i]];
    for(int m=0;m<256;m++)for(int t=1;t<=7;t++)
        val[m][t-1]=8*__builtin_popcount(m&((1<<t)-1))-t*__builtin_popcount(m);
    for(int m=0;m<256;m++)for(int n=0;n<256;n++)for(int t=0;t<7;t++)
        if(val[m][t]>val[n][t])cmp7[m][n]|=1<<t;
    for(int i=0;i<16;i++){
        int m=i<8?(1<<i):(255^(1<<(i-8)));sm[m]=i;
        for(int h=0;h<256;h++)for(int g=0;g<256;g++)for(int t=0;t<7;t++){
            int diff=val[m][t]+val[g][t]-val[h][t];
            if(diff>0)gt[i][h][g]|=1<<t;
            if(diff<0)lt_[i][h][g]|=1<<t;
        }
    }
    auto bad=[&](H j,H h){
        return cmp7[j.a][h.a]|(cmp7[j.b][h.b]<<7)|(cmp7[h.c][j.c]<<14);
    };
    vector<u64> dp(ns);array<array<long long,4>,8> totals{};
    array<int,4> first{};array<bool,8> printed{};
    vector<int> unresolved(nc);int done=0;
    auto start=chrono::steady_clock::now();
    for(int k=0;k<nf;k++){
        if(k%32==0 && chrono::steady_clock::now()-start>chrono::seconds(229))break;
        H h=fs[k];int r=__builtin_popcount(h.a);
        fill(dp.begin(),dp.end(),0);
        for(H f:fs){int i=id[bad(f,h)];if(i>=0)dp[i]|=bad(h,f);}
        for(int p=0;p<21;p++){
            H f=fs[pre[p]];int i=id[bad(f,h)|bad(h,f)];
            if(i>=0)dp[i]|=u64(1)<<(32+p);
        }
        auto pairs=[&](auto cb){
            for(int s:{1,7}){
                int t=(r-s+8)%8;if(!t)continue;
                for(int ia:by[s]){
                    H f=fs[ia];
                    auto a=gt[sm[f.a]][h.a],b=gt[sm[f.b]][h.b],c=lt_[sm[f.c]][h.c];
                    for(int ig:by[t]){
                        H g=fs[ig];
                        int mask=a[g.a]|(b[g.b]<<7)|(c[g.c]<<14);
                        if(cb(mask,ia,ig))return;
                    }
                }
            }
        };
        pairs([&](int m,int,int){int i=id[m];if(i>=0)dp[i]|=1u<<21;return false;});
        for(int i=1;i<ns;i++){
            u64 a=dp[i];
            for(int j=ends[i];j<ends[i+1];j++)a|=dp[par[j]];
            dp[i]=a;
        }
        for(int i=0;i<nc;i++){
            u64 a=dp[ci[i]];
            int mode=(a&(ALL^Z[i]))?0:((a>>32)&C[i])?1:(a&(1u<<21))?2:3;
            totals[r][mode]++;if(!i)first[mode]++;
            if(mode==3)unresolved[i]++;
            if(mode==2 && !printed[r]){
                bool verified=false;
                pairs([&](int m,int ia,int ig){
                    if(m&~Z[i])return false;
                    H f=fs[ia],g=fs[ig];int hh[3]={h.a,h.b,h.c};
                    int ff[3]={f.a,f.b,f.c},gg[3]={g.a,g.b,g.c};
                    for(int leg=0;leg<3;leg++)for(int j=0;j<7;j++)
                        if(!(Z[i]&(1<<(7*leg+j))))
                            assert((leg==2?-1:1)*(val[hh[leg]][j]-val[ff[leg]][j]-val[gg[leg]][j])>=0);
                    cout<<"CERT "<<r<<" "<<i<<" "<<k<<" "<<ia<<" "<<ig<<endl;
                    verified=true;return true;
                });
                assert(verified);printed[r]=true;
            }
        }
        done++;
    }
    cout<<"Completely processed physical facets "<<done<<" of "<<nf<<endl;
    cout<<"Rank: old domain-empty, old prefix transfer, NEW domain-empty, unresolved"<<endl;
    for(int r=1;r<8;r++)cout<<r<<" "<<totals[r][0]<<" "<<totals[r][1]<<" "<<totals[r][2]<<" "<<totals[r][3]<<endl;
    cout<<"Unmatched orbit in those disjoint bins:";
    for(int x:first)cout<<" "<<x;cout<<endl;
    if(done==nf)cout<<"Unresolved by these tests per class: "<<*min_element(unresolved.begin(),unresolved.end())
                    <<" .. "<<*max_element(unresolved.begin(),unresolved.end())<<endl;
}
'''
compiler=which("c++") or which("g++") or which("clang++")
assert compiler
with TemporaryDirectory(prefix="margin_sum_") as tmp:
    src=Path(tmp)/"s.cpp";exe=Path(tmp)/"s"
    src.write_text(cpp)
    run([compiler,"-std=c++17","-O3","-march=native",str(src),"-o",str(exe)],check=True)
    data=(f"{len(F)} {len(rows)}\n"+"\n".join(" ".join(map(str,h)) for h in F)+"\n"+
          " ".join(map(str,prefix))+"\n"+"\n".join(f"{z} {c}" for z,c in rows)+"\n")
    ans=run([str(exe)],input=data,text=True,capture_output=True,check=True)
    for line in ans.stdout.splitlines():
        if line.startswith("CERT "):
            r,i,k,j,g=map(int,line.split()[1:])
            print("Exact h >= f+g certificate, invariant gap masks",classes[i],
                  "physical (h,f,g)",(F[k],F[j],F[g]))
        else:
            print(line)
```
