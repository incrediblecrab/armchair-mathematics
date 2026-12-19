```python
from base64 import b85decode, b85encode
from zlib import decompress, compress
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic
import numpy as np

start=monotonic()
rows="""
2 5 13 36 37 41 45 50
3 5 8 14 15 35 37 39 41 42 46 48
4 6 7 14 15 16 18 24 28 38 45
5 8 10 11 13 17 24 32 36 40 46
6 16 19 22 31 33 36 42
7 13 14 17 24 31
8 12 16 22 25 27 42
9 10 14 21 31 32 34
10 16 24 27 39
11 17 26 31 33
12 13 15 18 20 23 26 27 30
13 19 21 22 24 34 36
14 15
15 16 25 31 33 36
16 17 18 19 22 32 33
17 21 23 27 28 29 34 35
18 21
19 25
20 24 25
21 22 27
22 24
23 25 26
24 26
25 27
"""
cert=set()
for line in rows.strip().splitlines():
    i,*js=map(int,line.split())
    cert.update((i,j) for j in js)
assert len(cert)==114
def mask(S): return sum(1<<s for s in S)
E=mask((0,1,51,52))
U=mask(range(2,51))
bench=tuple(k for k in range(53) if isqrt(1+24*k)**2==1+24*k)
caps=[0,1,2,3,3,4]+[sum(k<n for k in bench) for n in range(6,53)]
ws={}
for n in range(4,53):
    for d in range(1,52//(n-1)+1):
        for a in range(53-(n-1)*d):
            w=mask(range(a,a+n*d,d))
            c=caps[n]-(w&E).bit_count()
            m=w&U
            if c<min(m.bit_count(),9): ws[m]=min(c,ws.get(m,9))
# Retain a smaller, equivalent catalogue of capacities: each dropped
# bound follows from a single retained bound and the positions outside it.
windows={}
for m,c in sorted(ws.items(),key=lambda z:(z[1],-z[0].bit_count(),z[0])):
    if not any(k+(m&~w).bit_count()<=c for w,k in windows.items()):
        windows[m]=c

cpp=r'''
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using M=uint64_t;
struct Bound{M m;int c;};
vector<Bound> at[53];
M ban[53];
void visit(M prefix,M avail,int left){
    while(__builtin_popcountll(avail)>=left){
        int j=__builtin_ctzll(avail);
        M m=prefix|(M(1)<<j);
        avail&=avail-1;
        if(left==1){cout.write(reinterpret_cast<const char*>(&m),sizeof(m));continue;}
        M v=avail&~ban[j];
        for(auto b:at[j])
            if(__builtin_popcountll(m&b.m)==b.c)v&=~b.m;
        if(__builtin_popcountll(v)>=left-1)visit(m,v,left-1);
    }
}
int main(){
    M U,w; int np,nw,a,b,c;
    cin>>U>>np>>nw;
    while(np--){cin>>a>>b;ban[a]|=M(1)<<b;}
    while(nw--){
        cin>>w>>c;
        for(M t=w;t;t&=t-1)at[__builtin_ctzll(t)].push_back({w,c});
    }
    visit(0,U,9);
}
'''
pairs=sorted(cert|{(52-j,52-i) for i,j in cert})
data='\n'.join([f"{U} {len(pairs)} {len(windows)}"]+[f"{i} {j}" for i,j in pairs]+
               [f"{m} {c}" for m,c in windows.items()])+'\n'
with TemporaryDirectory(prefix="sq53core_") as tmp:
    path=Path(tmp)
    (path/"enum.cpp").write_text(cpp)
    run(["g++","-std=c++17","-O3","-march=native",str(path/"enum.cpp"),"-o",str(path/"enum")],check=True)
    raw=run([str(path/"enum")],input=data.encode(),capture_output=True,check=True).stdout
H=np.frombuffer(raw,dtype=np.uint64)|np.uint64(E)
print("Reversed sieve: using ONLY the 114 endpoint pair certificates, reflections and subwindows;",
      len(ws),"window bounds compressed to",len(windows),"; remaining patterns",len(H),flush=True)

four=decompress(b85decode(b"""c-oay$yGx!3>@p}U~Ym6L>>iDf{!T#`tX4QC>gJ@yby@~rp=>~?ElHn;qs;ed?1VahJcbnQ1yTkoF?-%`=I&GamA(ElpIZ-5HmzKlScL9y3ZE?$?zo>0PcDzTCo`8lU`qpNx~?3D-|KBcyw#P-?T)wER*&C?>13O{g^Il34}F1lb9{vvEeofl9#)@Bo0(vv6rT#Q>KwDFW89n(baJ+v1o8D<8Z~FGV<BbRU0=wum<o7!5g6A=d3~l-7S5MT)&fy+Z+fFNGJdikBa!gPEN<8dgQQ`Ss^*@;yoT}M%K$x^~!?LHhumXrz|-Z^uHEv?H<qRS@<8#$${A&K=%VBc@?("""))
def canon(u,v,w):
    d=gcd(gcd(u,v),w)
    u,v,w=u//d,v//d,w//d
    return min((u,v,w),(w-v,w-u,w))
qs=[(u,v,w) for w in range(3,53) for u,v in combinations(range(1,w),2)
    if (u,v,w)==canon(u,v,w)]
families=[s for k,s in enumerate(qs) if four[k//8]>>(k%8)&1]
assert len(families)==197
def cover(S):
    marked=np.zeros(len(H),dtype=bool)
    w=max(S)
    for shape in {tuple(S),tuple(sorted(w-s for s in S))}:
        for d in range(1,52//w+1):
            m=mask(d*s for s in shape)
            for t in range(53-d*w):
                z=np.uint64(m<<t)
                marked|=(H&z)==z
    return int.from_bytes(np.packbits(marked,bitorder="little").tobytes(),"little")
def greedy(covers,n):
    todo=(1<<n)-1
    chosen=[]
    while todo:
        key=min(covers,key=lambda s:(-(covers[s]&todo).bit_count(),s))
        k=(covers[key]&todo).bit_count()
        if not k: break
        chosen.append((key,k))
        todo&=~covers[key]
    return todo,chosen
remaining,chosen=greedy({s:cover((0,)+s) for s in families},len(H))
print("After using quartets alone, survivors",remaining.bit_count(),
      "; greedy primitive quartet families",chosen,flush=True)
rest=[]
while remaining:
    b=remaining&-remaining; remaining^=b
    rest.append(int(H[b.bit_length()-1]))
H=np.array(rest,dtype=np.uint64)
if len(H):
    sym=b85decode(b"""_hql~zO8U;IbECA*9tc!;r}&jeS@MZ3*3B$pL$Lv8l=CV1twi+$pIi>xWMg2p?GBS`>ZY)lvH*k=ZldoXSQE6RVe;nFu`t!7e;^qyvZWo7(-JlIh4NwC2+tXW45+pB+MpHC2IULYn>kJ_p=A^5obV?$8tcRuWTBOwR;V;GJIStpOtE`<x2281_=VIuL#tL1`0Wqz&|Z}AeYhw6IOZEjs6S<5JaCbI79%V=3_z;qgWKJIqRYltp@{;$+Ixwu<PG+Xn`6?LdnC0gb@{r1=64t2jU3p6gx#CNiY&<U@~JgTnAE~sJ&wWTqDBpp+cb~IF^i(F}5}6{LD88cp6dIiHJHmDv>~kz$;(o28i?4L6**};HezI1QRNE7=VG7LaPFk02K;^&JVnCL&7PtF))OcFTO=w7oc6EE;yk?lLQG%!4vd=a8M)=6e2KLat1*lXFy=x4t^Aejhu1-I3D0jA!;zH{V)Tl<1EsWmH`H|zzPgy<VYm0WRL;{9HZcPBw~5gQjw1k<)yqKrjpDO0}%l?gFpx<VT)Ed*<_9ykl>ORXQ3?ffNXUEHJ}oxq7bMT2`~T^fq+~JY#>AtBnnDrK>*oVEAz603IIgP3evk0<AkRchB!#-nl{IEj0lPa&4#2MMF9wcj48pQumA<(gcSoISVIyRfUyv{!U+PvaG?xTjw?|GBh;O&HYiUpZ^AX_R*OMfY79riHO$(HR;UUG28Lo#kdPXKOAb7ufY<2ZjT=cIi?|L45dl|S$OtGH!XXqRnzpwT&}9ek5r+uuOlveofVG?@srINo7Qq6I1*e80atNTpTJ3-s*#D@GJ`D""")
    ss=[(w,i,j) for w in range(5,53) for i,j in combinations(range(1,(w-1)//2+1),2)]
    sf={(w,i,j) for k,(w,i,j) in enumerate(ss)
        if sym[k//8]>>(k%8)&1 and gcd(w,gcd(i,j))==1}
    remaining,chosen=greedy({(w,i,j):cover((0,i,j,w-j,w-i,w)) for w,i,j in sf},len(H))
    print("After symmetric rules, survivors",remaining.bit_count(),
          "; greedy primitive symmetric families (w,i,j)",chosen)
    assert remaining==0
print("Seconds",round(monotonic()-start,2))
```
