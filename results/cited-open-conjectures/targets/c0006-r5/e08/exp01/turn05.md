```python
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path

# At equality we can peel either the next OUTER or the next INNER edge
# of the same AP13. From either end the 11 moves are C,R,C,...,C.
# Outer: leftmost per column / rightmost per row. Inner: rightmost per
# column / leftmost per row. Reversing the deletions extends a surviving
# edge in both directions; the two extensions use opposite endpoints.
# After a outer and b inner rounds, cells have i >= L, j <= R, j-i > b.
# Each round still deletes at most 29-a-b edges. Thus every eligible
# line must be nonempty, including the lines having just one cell.
forced = set()
for a in range(11):
    for b in range(11-a):
        L, R = 1+(a+1)//2, 30-a//2
        if a%2 == 0 or b%2 == 0:
            forced.add((L,L+b+1))
        if a%2 or b%2:
            forced.add((R-b-1,R))
pred = {(i,j) for i in range(1,31) for j in range(i+1,31)
        if i+j <= 13 or i+j >= 50}
assert forced == pred, (forced-pred,pred-forced)
print("mandatory blue positions:",len(forced),
      "at left",sum(i+j<=13 for i,j in forced),
      "at right",sum(i+j>=50 for i,j in forced),flush=True)

# Check the mixed-deletion inference independently on every small colouring.
from itertools import product, combinations
for N,ell in ((6,5),(6,6)):
    edges=list(combinations(range(N),2))
    eid={e:i for i,e in enumerate(edges)}
    paths=[]
    for s in combinations(range(N),ell):
        v=[s[i//2] if i%2==0 else s[-1-i//2] for i in range(ell)]
        paths.append(sum(1<<eid[tuple(sorted(e))] for e in zip(v,v[1:])))
    eq=0
    for blue in range(1<<len(edges)):
        if blue.bit_count()!=len(edges)-(N-ell+2)*(N-ell+1)//2: continue
        if any(blue&p==p for p in paths):continue
        eq+=1
        for seq in product((0,1),repeat=ell-2):
            B=blue
            a=b=0
            for t,inner in enumerate(seq):
                # For even ell the last move (first from inside) is a row.
                col=(b%2==(ell%2==0)) if inner else (a%2==0)
                hit={}
                for z,(i,j) in enumerate(edges):
                    if B>>z&1:
                        key=j if col else i
                        order=(i if col else -j)*(-1 if inner else 1)
                        if key not in hit or order<hit[key][0]:
                            hit[key]=(order,z)
                assert len(hit)==N-1-t
                for _,z in hit.values():B^=1<<z
                a+=not inner;b+=inner
            assert not B
    print("small equality colourings passing every schedule",N,ell,eq,flush=True)

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
rows = [(g,w) for g,ws in json.loads(zlib.decompress(base64.b85decode(payload))) for w in ws]
inp=''.join(f"{len(g)} {' '.join(map(str,g))} {' '.join(map(str,w))}\n" for g,w in rows)

src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,11>;using U=uint64_t;
struct Side{A c;int s;};
int n,S;A g,w,step,deg;
vector<Side> opts[2];
void build(int side,A& a,int x,int k,int forbidden,int s){
    if(!k){opts[side].push_back({a,s});return;}
    if(x==n)return;
    build(side,a,x+1,k,forbidden,s);
    if(!(forbidden>>x&1)){
        for(int t=1;t<=min(k,w[x]);t++){
            a[x]=t;build(side,a,x+1,k-t,forbidden|g[x],s+t*step[x]);
        }
        a[x]=0;
    }
}
vector<U> half(int side,int B){
    int ext=6-side;
    const auto &v=opts[side];
    vector<U> f(size_t(S)*B);
    for(int k=0;k<(int)v.size();k++)f[size_t(v[k].s)*B+k/64]|=U(1)<<(k%64);
    // For the first t core letters, the union of their red exterior
    // neighbours must fit in the innermost t-1 left slots (t-2 right).
    // The sets are nested, so satisfying all these counts is sufficient
    // for an exterior permutation satisfying every mandatory-blue position.
    vector<unsigned char> unionWeight(size_t(v.size())*(1<<n));
    for(int k=0;k<(int)v.size();k++)for(int m=1;m<(1<<n);m++)
        unionWeight[(k<<n)+m]=unionWeight[(k<<n)+(m&(m-1))]+v[k].c[__builtin_ctz(m)];
    A a{},red{};int p=0;
    for(int s=0;s<S-1;s++){
        if(p>=ext&&p<15){
            U* here=f.data()+size_t(s)*B;
            U any=0;for(int k=0;k<B;k++)any|=here[k];
            if(any&&p>ext&&p<=ext+6){
                int ceiling=max(0,p-ext-1-side);
                any=0;
                for(int k=0;k<B;k++){
                    U bits=here[k];
                    while(bits){
                        int j=__builtin_ctzll(bits),q=64*k+j;bits&=bits-1;
                        int m=0;
                        for(int x=0;x<n;x++)if(a[x]>v[q].c[x])m|=g[x];
                        if(unionWeight[(q<<n)+m]>ceiling)here[k]^=U(1)<<j;
                    }
                    any|=here[k];
                }
            }
            if(any)for(int x=0;x<n;x++)
                if(a[x]<w[x]&&red[x]<=p-ext&&deg[x]-red[x]<=18+ext-p){
                    U* to=here+size_t(step[x])*B;
                    for(int k=0;k<B;k++)to[k]|=here[k];
                }
        }
        for(int x=0;;x++){
            int d=a[x]==w[x]?-w[x]:1;a[x]+=d;p+=d;
            for(int m=g[x];m;m&=m-1)red[__builtin_ctz(m)]+=d;
            if(d==1)break;
        }
    }
    return f;
}
int main(){
    long long sums[2][4]{};int id=0;
    while(cin>>n){
        S=1;deg={};
        for(int x=0;x<n;x++)cin>>g[x];
        for(int x=0;x<n;x++){cin>>w[x];step[x]=S;S*=1+w[x];}
        for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(g[x]>>y&1)deg[x]+=w[y];
        A a{};int B[2];vector<U> f[2];
        for(int j=0;j<2;j++){
            opts[j].clear();build(j,a,0,6-j,0,0);B[j]=(opts[j].size()+63)/64;
            f[j]=half(j,B[j]);
        }
        vector<U> pairs(opts[0].size()*B[1]);int joins=0;
        for(int s=0;s<S;s++){
            const U *l=f[0].data()+size_t(s)*B[0],*r=f[1].data()+size_t(S-1-s)*B[1];
            U any=0;for(int k=0;k<B[1];k++)any|=r[k];if(!any)continue;
            bool joined=false;
            for(int k=0;k<B[0];k++)for(U bits=l[k];bits;bits&=bits-1){
                int q=64*k+__builtin_ctzll(bits);joined=true;
                for(int t=0;t<B[1];t++)pairs[q*B[1]+t]|=r[t];
            }
            joins+=joined;
        }
        int count=0;for(U u:pairs)count+=__builtin_popcountll(u);
        auto &st=sums[n==11];st[0]++;st[1]+=count;st[2]+=joins;st[3]+=(count!=0);
        if(id%30==0||!count)cout<<"graph "<<id<<" feasible exterior splits "<<count
                                    <<" feasible midpoint multisets "<<joins<<endl;
        id++;
    }
    for(int i=0;i<2;i++){
        cout<<"n="<<(i?11:8)<<" graphs/splits/join-multisets/graphs-surviving";
        for(long long z:sums[i])cout<<" "<<z;cout<<endl;
    }
}
"""
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"mid.cpp",Path(d)/"mid"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=inp,text=True,check=True,timeout=275)
```
