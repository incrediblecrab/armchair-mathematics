```python
from base64 import b85decode
from zlib import decompress
from itertools import combinations
from math import gcd, isqrt, comb
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic

start = monotonic()
sym = b85decode(b"""_hql~zO8U;IbECA*9tc!;r}&jeS@MZ3*3B$pL$Lv8l=CV1twi+$pIi>xWMg2p?GBS`>ZY)lvH*k=ZldoXSQE6RVe;nFu`t!7e;^qyvZWo7(-JlIh4NwC2+tXW45+pB+MpHC2IULYn>kJ_p=A^5obV?$8tcRuWTBOwR;V;GJIStpOtE`<x2281_=VIuL#tL1`0Wqz&|Z}AeYhw6IOZEjs6S<5JaCbI79%V=3_z;qgWKJIqRYltp@{;$+Ixwu<PG+Xn`6?LdnC0gb@{r1=64t2jU3p6gx#CNiY&<U@~JgTnAE~sJ&wWTqDBpp+cb~IF^i(F}5}6{LD88cp6dIiHJHmDv>~kz$;(o28i?4L6**};HezI1QRNE7=VG7LaPFk02K;^&JVnCL&7PtF))OcFTO=w7oc6EE;yk?lLQG%!4vd=a8M)=6e2KLat1*lXFy=x4t^Aejhu1-I3D0jA!;zH{V)Tl<1EsWmH`H|zzPgy<VYm0WRL;{9HZcPBw~5gQjw1k<)yqKrjpDO0}%l?gFpx<VT)Ed*<_9ykl>ORXQ3?ffNXUEHJ}oxq7bMT2`~T^fq+~JY#>AtBnnDrK>*oVEAz603IIgP3evk0<AkRchB!#-nl{IEj0lPa&4#2MMF9wcj48pQumA<(gcSoISVIyRfUyv{!U+PvaG?xTjw?|GBh;O&HYiUpZ^AX_R*OMfY79riHO$(HR;UUG28Lo#kdPXKOAb7ufY<2ZjT=cIi?|L45dl|S$OtGH!XXqRnzpwT&}9ek5r+uuOlveofVG?@srINo7Qq6I1*e80atNTpTJ3-s*#D@GJ`D""")
four = decompress(b85decode(b"""c-oay$yGx!3>@p}U~Ym6L>>iDf{!T#`tX4QC>gJ@yby@~rp=>~?ElHn;qs;ed?1VahJcbnQ1yTkoF?-%`=I&GamA(ElpIZ-5HmzKlScL9y3ZE?$?zo>0PcDzTCo`8lU`qpNx~?3D-|KBcyw#P-?T)wER*&C?>13O{g^Il34}F1lb9{vvEeofl9#)@Bo0(vv6rT#Q>KwDFW89n(baJ+v1o8D<8Z~FGV<BbRU0=wum<o7!5g6A=d3~l-7S5MT)&fy+Z+fFNGJdikBa!gPEN<8dgQQ`Ss^*@;yoT}M%K$x^~!?LHhumXrz|-Z^uHEv?H<qRS@<8#$${A&K=%VBc@?("""))
assert sum(x.bit_count() for x in sym)==2174
assert sum(x.bit_count() for x in four)==197

def mask(S): return sum(1<<s for s in S)
def flagged(data,k): return data[k//8] & (1<<(k%8))
def canon(u,v,w):
    d=gcd(gcd(u,v),w)
    u,v,w=u//d,v//d,w//d
    return min((u,v,w),(w-v,w-u,w))

ss=[(w,i,j) for w in range(5,53) for i,j in combinations(range(1,(w-1)//2+1),2)]
qs=[(u,v,w) for w in range(3,53) for u,v in combinations(range(1,w),2)
    if (u,v,w)==canon(u,v,w)]
assert len(ss)==5200 and len(qs)==9569
forbid=set()
for k,(w,i,j) in enumerate(ss):
    if flagged(sym,k):
        m=mask((0,i,j,w-j,w-i,w))
        forbid.update(m<<t for t in range(53-w))
assert len(forbid)==30269
for S in [(0,11,14,17,32,47),(11,14,17,32,47,52),(0,1,4,14,17,32),
          (0,2,15,29,42,44),(0,1,8,44,51,52)]:
    S=tuple(s-min(S) for s in S)
    w=max(S)
    for shape in (S,tuple(w-s for s in S)):
        for d in range(1,52//w+1):
            m=mask(d*s for s in shape)
            forbid.update(m<<t for t in range(53-d*w))
assert len(forbid)==30347
badq={shape for k,shape in enumerate(qs) if flagged(four,k)}
for w in range(3,53):
    for u,v in combinations(range(1,w),2):
        if canon(u,v,w) in badq:
            m=mask((0,u,v,w))
            forbid.update(m<<t for t in range(53-w))
assert len(forbid)==30347+7334

E=mask((0,1,51,52))
universe=mask(range(2,51))
R={m&~E for m in forbid}
assert 0 not in R
U=universe & ~sum(m for m in R if m.bit_count()==1)
assert (universe^U)==mask((2,50))
R={m for m in R if not m&~U}
# Dropping a superset of an already forbidden set is exact.
kept=set()
for m in sorted(R,key=int.bit_count):
    h=(m-1)&m
    while h and h not in kept: h=(h-1)&m
    if not h: kept.add(m)
bench=tuple(k for k in range(53) if isqrt(1+24*k)**2==1+24*k)
caps=[0,1,2,3,3,4]+[sum(k<n for k in bench) for n in range(6,53)]
W={}
for n in range(4,53):
    for d in range(1,52//(n-1)+1):
        for t in range(53-(n-1)*d):
            w=mask(range(t,t+n*d,d))
            c=caps[n]-(w&E).bit_count()
            m=w&U
            if c<min(m.bit_count(),9):
                assert c>=1
                W[m,d]=min(c,W.get((m,d),9))
print("Explicit catalogue used: 7334 quartets, 30347 sextuples;",
      "minimal endpoint-reduced remaining rules",dict(sorted(Counter(m.bit_count() for m in kept).items())),
      "nonvacuous window masks with steps",len(W),flush=True)

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using M=uint64_t;
int pc(M m){return __builtin_popcountll(m);}
int low(M m){return __builtin_ctzll(m);}
int high(M m){return 63-__builtin_clzll(m);}
M bit(int j){return M(1)<<j;}
M above(int j){return ~(bit(j+1)-1);}
M singleban[53],pairban[53][53],unit[53][53][10];
struct Head { M req,ban; };
struct Window { M between, ban[10]{}; };
vector<Head> head[53][53];
vector<Window> win[53][53];
map<M,M> headbuild[53][53];
uint64_t freq[53][53],nodes[10];
M firstset;
int picks[9];
uint64_t dfs(int dep,M prefix,M avail){
    ++nodes[dep];
    if(dep==8){
        if(!firstset && avail)firstset=prefix|bit(low(avail));
        for(M a=avail;a;a&=a-1){
            int j=low(a);
            for(int p=0;p<8;++p)++freq[picks[p]][j];
        }
        return pc(avail);
    }
    uint64_t total=0;
    while(pc(avail)>=9-dep){
        int j=low(avail);
        avail&=avail-1;
        M ban=singleban[j];
        for(int p=0;p<dep;++p){
            int h=picks[p];
            ban |= pairban[j][h] | unit[j][h][dep-p+1];
            for(const auto &r:head[j][h])
                if((prefix&r.req)==r.req)ban|=r.ban;
            for(const auto &v:win[j][h])
                ban |= v.ban[2+pc(prefix&v.between)];
        }
        M next=avail&~ban;
        if(pc(next)<8-dep)continue;
        picks[dep]=j;
        uint64_t n=dfs(dep+1,prefix|bit(j),next);
        total+=n;
        for(int p=0;p<dep;++p)freq[picks[p]][j]+=n;
    }
    return total;
}
int main(){
    M U; int nr,nw;
    cin>>U>>nr>>nw;
    while(nr--){
        M m;cin>>m;
        int last=high(m); M stop=bit(last);m^=stop;
        int j=high(m);m^=bit(j);
        if(!m){singleban[j]|=stop;continue;}
        int h=high(m);m^=bit(h);
        if(!m)pairban[j][h]|=stop;
        else headbuild[j][h][m]|=stop;
    }
    for(int j=0;j<53;++j)for(int h=0;h<j;++h)
        for(auto kv:headbuild[j][h])head[j][h].push_back({kv.first,kv.second});
    while(nw--){
        M m;int d,c;cin>>m>>d>>c;
        for(M a=m;a;a&=a-1){
            int j=low(a);M stop=m&above(j);
            if(!stop)continue;
            if(c==1){singleban[j]|=stop;continue;}
            for(M b=m&(bit(j)-1);b;b&=b-1){
                int h=low(b);
                M between=m&above(h)&(bit(j)-1);
                if(c>2+pc(between))continue;
                if(c==2){pairban[j][h]|=stop;continue;}
                if(d==1){
                    for(int t=c;t<=9;++t)unit[j][h][t]|=stop;
                }else{
                    auto &v=win[j][h];
                    auto it=find_if(v.begin(),v.end(),[&](const Window&w){return w.between==between;});
                    if(it==v.end()){Window w{};w.between=between;v.push_back(w);it=v.end()-1;}
                    for(int t=c;t<=9;++t)it->ban[t]|=stop;
                }
            }
        }
    }
    uint64_t count=dfs(0,0,U);
    cout<<count<<" "<<firstset<<"\n";
    for(int i=0;i<9;++i)cout<<nodes[i]<<" ";
    cout<<"\n";
    for(int i=2;i<=50;++i)for(int j=i+1;j<=50;++j)cout<<freq[i][j]<<" ";
    cout<<"\n";
}
'''
data='\n'.join([f"{U} {len(kept)} {len(W)}"]+[str(m) for m in kept]+
               [f"{m} {d} {c}" for (m,d),c in W.items()])+'\n'
with TemporaryDirectory(prefix="sq53enum_") as tmp:
    path=Path(tmp)
    (path/"count.cpp").write_text(cpp)
    run(["g++","-std=c++17","-O3","-march=native",str(path/"count.cpp"),"-o",str(path/"count")],check=True)
    lines=run([str(path/"count")],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
n,example=map(int,lines[0].split())
F=dict(zip(combinations(range(2,51),2),map(int,lines[2].split()),strict=True))
assert sum(F.values())==comb(9,2)*n
assert all(v==F[52-j,52-i] for (i,j),v in F.items())
if n:
    assert example.bit_count()==9 and not example&~U
    assert all((example|E)&m!=m for m in forbid)
    assert all((example&m).bit_count()<=c for (m,d),c in W.items())
print("Surviving nine-sets",n,"of",comb(49,9),"DFS nodes by depth",lines[1])
print("First surviving index set (not a progression):",tuple(k for k in range(53) if (example|E)>>k&1))
ranked=sorted([(v,i,j) for (i,j),v in F.items() if v and (i,j)<=(52-j,52-i)],reverse=True)
print("Most frequent unresolved endpoint pairs up to reflection (count,i,j):",ranked[:35])
print("Pairs occurring in at least one nine-set:",sum(bool(v) for v in F.values()))
print("Seconds",round(monotonic()-start,2))
```
