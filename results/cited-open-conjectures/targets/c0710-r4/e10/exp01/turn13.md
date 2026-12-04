```python
from itertools import combinations
from functools import reduce
from operator import or_
from math import gcd
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, base64, zlib
import numpy as np

raw=zlib.decompress(base64.b85decode("c-jTQ0k)zb006*;fPjQTNJL~>N@iAkD%b9RvYi1L1P}p)0b&5>ASZw_zzV=55GAN2kP1i#wi?t1m>t+V;10kI;NU@b2A3Z60~i7r5(rl?Kfo)3^ak$_SbrJB8DSY0nW(Z#WlCqpX4YlxIUA>JnzLujV#?A7A_6gmq=1w|+CyGKsiCT&-oe_!V+-30yiV{D;VZ%ThUp8xE5ZyBj+j8qA?uM#$hW8;(Kw@LLTN#t73UmNfw{yRg~b+^8tXka2kblC4!8^WGU8#v;f}8}p8xP8;rPwD%9YKv%WadpHg7{77eXt-B-v;pYN8LM_GH%(*O5~o!%V`1+#;FZ<h78$l`=(zp_Qe|QPWV{Qg^1lr%j;kNY4}PXF5juTv(wQubFgACZ><9ZkX-Zp=ZsNbrZWK_F7r|72FiU7Rnbs6d@L4;$qLG=ceQK!uLJ*S3X33P5k!Z_l3{@Ho|Rezv<&9q|LmF(u?XSWFyo`=uVi6u!Css;xvoyDK4?Bno_l;pUU=G$+p^s>M&K!qndtF_tFGuN9iWnMi~}W2W75mH!62m{-KUfb&9G>>iky2qQbweowjb?Hc{83HaG2G`m*TotJ_a~UW|L0Lp06Xv|sD~tbg0nV!PFze|wjl|GMMi+MhqJzWMzJ|Drv)"))
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
using namespace std;using U=uint64_t;
U ban[57][57][57]; int t[13],sp[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
void dfs(int d,U m,U av){
 if(d==13){fwrite(&m,8,1,stdout);return;}
 const int ix[]={0,12,1,11,2,10,3,9,4,8,5,7,6};int k=ix[d],l=0,h=56;
 for(int j=0;j<d;j++){int i=ix[j];if(i<k)l=max(l,t[i]+sp[k-i+1]);else h=min(h,t[i]-sp[i-k+1]);}
 if(l>h)return;U b=av&((2ULL<<h)-(1ULL<<l));
 while(b){int x=__builtin_ctzll(b);b&=b-1;U a=av&~(1ULL<<x);
 for(int j=0;j<d;j++)for(int i=0;i<j;i++)a&=~ban[x][t[ix[j]]][t[ix[i]]];
 t[k]=x;dfs(d+1,m|(1ULL<<x),a);}
}
int main(){unsigned char s[4]={};while(fread(s+1,1,3,stdin)==3){
 for(int g=1;g*s[3]<=56;g++)for(int a=0;a+g*s[3]<=56;a++)for(int r=0;r<2;r++){
 array<int,4> v;for(int j=0;j<4;j++)v[j]=a+g*(r?s[3]-s[j]:s[j]);sort(v.begin(),v.end());
 do{ban[v[0]][v[1]][v[2]]|=1ULL<<v[3];}while(next_permutation(v.begin(),v.end()));}}
 dfs(0,0,(1ULL<<57)-1);}
'''
with TemporaryDirectory() as td:
    p=Path(td);(p/"m.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"m.cpp"),"-o",str(p/"m")],check=True)
    M=np.sort(np.frombuffer(subprocess.run([str(p/"m")],input=raw,capture_output=True,check=True).stdout,"<u8"))
def word(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
bits=[word(((M>>i)&1).astype("B")) for i in range(57)]
def cut(S):
    D=S[-1]; h=0
    for g in range(1,56//D+1):
        for a in range(57-g*D):
            for T in (S,tuple(D-i for i in S[::-1])):
                w=bits[a]
                for i in T[1:]: w&=bits[a+g*i]
                h|=w
    return h
def canon(S):
    g=gcd(*(i-S[0] for i in S))
    T=tuple((i-S[0])//g for i in S)
    return min(T,tuple(T[-1]-v for v in reversed(T)))
F={(0,*raw[i:i+3]) for i in range(0,len(raw),3)}
five=sorted({canon((0,)+s) for s in combinations(range(1,19),4)})
five=[S for S in five if S!=(0,3,4,10,13) and not any(canon(I) in F for I in combinations(S,4))]
fc=[cut(S) for S in five]
U=(1<<len(M))-1; N=cut((0,3,4,10,13))
H=reduce(or_,map(cut,[(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
                      (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
                      (0,1,2,12,53,55),(0,1,11,30,41,52)]))
R=word(np.array([int(m)<int(f"{int(m):057b}"[::-1],2) for m in M]))
# Can the reflection convention yield both historical counts via 21 old
# five-class cuts? Branch only on cuts that can help attain the inside quota.
outside,inside=R&~N,R&N
budget=outside.bit_count()-46812
goal=inside.bit_count()-2414
nodes=0
def feasible(A,B,left,remaining):
    global nodes
    nodes+=1
    if B.bit_count()>=goal:return True
    if not left:return False
    options=[]
    for a,b in remaining:
        if b&~B and (A|a).bit_count()<=budget:
            options.append((a,b))
    options.sort(key=lambda t:(t[1]&~B).bit_count(),reverse=True)
    if (B|reduce(or_,(b for _,b in options),0)).bit_count()<goal:return False
    for i,(a,b) in enumerate(options):
        if B.bit_count()+sum((v&~B).bit_count() for _,v in options[i:i+left])<goal:break
        if feasible(A|a,B|b,left-1,options[i+1:]):return True
    return False
ok=feasible(0,0,21,[(outside&v,inside&v) for v in fc])
print("Reflection-only reconstruction: outside budget",budget,"inside quota",goal,
      "can reach quota",ok,"exact branch nodes",nodes,flush=True)

# Check whether imposing the known Q bounds also on proper subprogressions
# could be the missing mask convention. These are reconstruction diagnostics,
# not exclusions attributed to Chabauty. The minimum span is in units of g.
sp=[0,0,1,2,4,7,12,15,22,26,35,40,51,54]
bad=np.zeros(len(M),bool)
pc=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
for g in range(2,15):
    bg=np.zeros(len(M),bool)
    for k in range(4,13):
        for a in range(57):
            L=min(sp[k],1+(56-a)//g)
            if L<k:continue
            u=sum(1<<(a+g*j) for j in range(L))
            count=pc[(M&u).view(np.uint8).reshape(-1,8)].sum(axis=1)
            bg|=count>=k
    delta=bg&~bad
    if delta.any():
        w=word(delta)
        print("Previously uncounted masks violating subprogression Q bound at index dilation",g,
              "pre/post-five",w.bit_count(),(w&~N).bit_count())
    bad|=bg
V=U&~word(bad)
for name,W in [("placed",U),("mod reflection",R),("first hit 0",bits[0])]:
    b=V&W
    print(name,"after all subprogression tests: pre/new-five/post/successful",
          b.bit_count(),(b&N).bit_count(),(b&~N).bit_count(),(b&~N&H).bit_count(),
          "large enough for historical pre and overlap:",
          b.bit_count()>=49226 and (b&N).bit_count()>=2414 and (b&~N).bit_count()>=46812)
```
