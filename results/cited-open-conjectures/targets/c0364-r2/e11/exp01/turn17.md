```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
import numpy as np

# Test all physical facets, not just prefix facets. If margin h is greater
# than another proper margin on the whole positive gap support, its
# margin-one domain is empty. If it equals a previously certified prefix
# margin on that support, transfer the count bound, not a defect index.
V=[(i,j) for i in range(9) for j in range(i,9)]
ix={v:i for i,v in enumerate(V)}
edges=defaultdict(list)
def edge(a,b): return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        edges[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j: tri((i,j),(i+1,j+1),(i+1,j))
E=sorted(e for e,ws in edges.items() if len(ws)==2)
eid={e:i for i,e in enumerate(E)}
R=np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d=edges[a,b]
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
            if bot!=word[s] or dl!=d: continue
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
        h=((suf,pre,suf),(pre,suf,suf),(pre,pre,pre))[o]
        prefix.append(fi[h])
        # Each invariant leg contributes a centered prefix (input) or
        # suffix (output). The third invariant leg is -reverse(nu).
        for k,m in enumerate(h):
            original=set(i for i in range(8) if m>>i&1)
            invariant={7-i for i in original} if k==2 else original
            assert invariant==(set(range(8-r,8)) if k==o else set(range(r)))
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
print("Verified puzzle identities:",total,"; physical incidences:",len(F)*len(rows),
      "; prefix orientation checks:",len(prefix),flush=True)

# For target h and comparator j, let bad(j) be the coordinates where
# j>h in the exact trace-eliminated gap basis and good(j) those where
# j<h. At zero-gap mask Z, strict domination is equivalent to
# (OR_{bad(j) subset Z} good(j)) intersect complement(Z) != empty.
# Compute this subset transform on the downward closure of the class masks.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using u32=uint32_t;
using u64=uint64_t;
struct H{int a,b,c;};
const int ALL=(1<<21)-1;
int cmp7[256][256],val[256][7];
int main(){
    int nf,nc;cin>>nf>>nc;
    vector<H> fs(nf);for(auto&f:fs)cin>>f.a>>f.b>>f.c;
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
    for(int j=0;j<ns;j++)id[states[j]]=j;
    vector<int> ends(ns+1),par,ci(nc);
    for(int j=0;j<ns;j++){
        for(int t=states[j];t;t&=t-1)par.push_back(id[states[j]^(t&-t)]);
        ends[j+1]=par.size();
    }
    for(int i=0;i<nc;i++)ci[i]=id[Z[i]];
    for(int m=0;m<256;m++)for(int t=1;t<=7;t++)
        val[m][t-1]=8*__builtin_popcount(m&((1<<t)-1))-t*__builtin_popcount(m);
    for(int m=0;m<256;m++)for(int n=0;n<256;n++)for(int t=0;t<7;t++)
        if(val[m][t]>val[n][t])cmp7[m][n]|=1<<t;
    auto bad=[&](H j,H h){
        return cmp7[j.a][h.a]|(cmp7[j.b][h.b]<<7)|(cmp7[h.c][j.c]<<14);
    };
    cout<<"Downward-closed support states "<<ns<<" arcs "<<par.size()<<endl;
    array<array<long long,3>,8> totals{};
    array<int,3> unmatched{};
    vector<int> open(nc);vector<u64> dp(ns);int done=0;
    auto start=chrono::steady_clock::now();
    for(int k=0;k<nf;k++){
        if(k%32==0 && chrono::steady_clock::now()-start>chrono::seconds(229))break;
        fill(dp.begin(),dp.end(),0);
        H h=fs[k];
        for(const H j:fs){
            int it=id[bad(j,h)];
            if(it>=0)dp[it]|=bad(h,j);
        }
        for(int p=0;p<21;p++){
            H j=fs[pre[p]];int it=id[bad(j,h)|bad(h,j)];
            if(it>=0)dp[it]|=u64(1)<<(32+p);
        }
        for(int i=1;i<ns;i++){
            u64 u=dp[i];
            for(int j=ends[i];j<ends[i+1];j++)u|=dp[par[j]];
            dp[i]=u;
        }
        for(int i=0;i<nc;i++){
            u64 u=dp[ci[i]];
            int mode=(u32(u)&(ALL^Z[i]))?0:((u>>32)&C[i])?1:2;
            if(k%239==0 && i==(k*7919LL+3)%nc){
                int direct=2;
                for(int p=0;p<21;p++)
                    if((C[i]&(1<<p)) && !((bad(h,fs[pre[p]])|bad(fs[pre[p]],h))&~Z[i]))direct=1;
                for(H j:fs)if(!(bad(j,h)&~Z[i]) && (bad(h,j)&~Z[i]))direct=0;
                assert(direct==mode);
            }
            totals[__builtin_popcount(h.a)][mode]++;
            if(mode==2)open[i]++;
            if(!i)unmatched[mode]++;
        }
        done++;
    }
    cout<<"Physical facets fully processed "<<done<<" of "<<nf<<endl;
    cout<<"Rank: strict margin-one domain empty; count >=4 by prefix transfer on remaining; unresolved"<<endl;
    for(int r=1;r<=7;r++)cout<<r<<" "<<totals[r][0]<<" "<<totals[r][1]<<" "<<totals[r][2]<<endl;
    cout<<"Unmatched orbit, same disjoint bins: "<<unmatched[0]<<" "<<unmatched[1]<<" "<<unmatched[2]<<endl;
    if(done==nf){
        cout<<"Range of unresolved physical facets per orbit "<<*min_element(open.begin(),open.end())
            <<" .. "<<*max_element(open.begin(),open.end())<<endl;
    }
}
'''
compiler=which("c++") or which("g++") or which("clang++")
assert compiler
with TemporaryDirectory(prefix="physical_horn_") as tmp:
    src=Path(tmp)/"s.cpp";exe=Path(tmp)/"s"
    src.write_text(cpp)
    run([compiler,"-std=c++17","-O3","-march=native",str(src),"-o",str(exe)],check=True)
    data=(f"{len(F)} {len(rows)}\n"+"\n".join(" ".join(map(str,h)) for h in F)+"\n"+
          " ".join(map(str,prefix))+"\n"+"\n".join(f"{z} {c}" for z,c in rows)+"\n")
    run([str(exe)],input=data,text=True,check=True)
```
