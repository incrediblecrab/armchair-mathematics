```python
from itertools import combinations
from math import gcd
from collections import Counter
from pathlib import Path
from hashlib import sha256
import base64, zlib, tempfile, subprocess
import numpy as np

packed = "c-jTQ0k)zb006*;fPjQTNJL~>N@iAkD%b9RvYi1L1P}p)0b&5>ASZw_zzV=55GAN2kP1i#wi?t1m>t+V;10kI;NU@b2A3Z60~i7r5(rl?Kfo)3^ak$_SbrJB8DSY0nW(Z#WlCqpX4YlxIUA>JnzLujV#?A7A_6gmq=1w|+CyGKsiCT&-oe_!V+-30yiV{D;VZ%ThUp8xE5ZyBj+j8qA?uM#$hW8;(Kw@LLTN#t73UmNfw{yRg~b+^8tXka2kblC4!8^WGU8#v;f}8}p8xP8;rPwD%9YKv%WadpHg7{77eXt-B-v;pYN8LM_GH%(*O5~o!%V`1+#;FZ<h78$l`=(zp_Qe|QPWV{Qg^1lr%j;kNY4}PXF5juTv(wQubFgACZ><9ZkX-Zp=ZsNbrZWK_F7r|72FiU7Rnbs6d@L4;$qLG=ceQK!uLJ*S3X33P5k!Z_l3{@Ho|Rezv<&9q|LmF(u?XSWFyo`=uVi6u!Css;xvoyDK4?Bno_l;pUU=G$+p^s>M&K!qndtF_tFGuN9iWnMi~}W2W75mH!62m{-KUfb&9G>>iky2qQbweowjb?Hc{83HaG2G`m*TotJ_a~UW|L0Lp06Xv|sD~tbg0nV!PFze|wjl|GMMi+MhqJzWMzJ|Drv)"
quartets = zlib.decompress(base64.b85decode(packed))
F = {(0,*quartets[j:j+3]) for j in range(0,len(quartets),3)}
certs = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
         (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
         (0,1,2,12,53,55),(0,1,11,30,41,52)]
new = (0,3,4,10,13)
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
using namespace std; using U=uint64_t;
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
with tempfile.TemporaryDirectory() as td:
    p=Path(td); (p/"m.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"m.cpp"),"-o",str(p/"m")],check=True)
    M=np.sort(np.frombuffer(subprocess.run([str(p/"m")],input=quartets,capture_output=True,check=True).stdout,"<u8"))
assert len(M)==len(np.unique(M))==102678
def word(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
bits=[word(((M>>i)&1).astype("B")) for i in range(57)]
def incidence(S):
    D=S[-1]; out=0
    for g in range(1,56//D+1):
        for a in range(57-g*D):
            for T in (S,tuple(D-j for j in reversed(S))):
                u=bits[a]
                for j in T[1:]:u &= bits[a+g*j]
                out |= u
    return out
def canon(S):
    g=gcd(*(i-S[0] for i in S))
    T=tuple((i-S[0])//g for i in S)
    return min(T,tuple(T[-1]-v for v in reversed(T)))
five=sorted({canon((0,)+s) for s in combinations(range(1,19),4)})
five=[S for S in five if S!=new and not any(canon(I) in F for I in combinations(S,4))]
fc=[incidence(S) for S in five]
U=(1<<len(M))-1; N=incidence(new)
hits=[incidence(S) for S in certs]
H=0
for h in hits:H|=h
def idxs(w):
    return np.flatnonzero(np.unpackbits(np.frombuffer(w.to_bytes((len(M)+7)//8,"little"),dtype="B"),bitorder="little")[:len(M)])
def digest(w):
    return sha256(M[idxs(w)].astype("<u8").tobytes()).hexdigest()
rev=np.array([int(f"{int(m):057b}"[::-1],2) for m in M],dtype=np.uint64)
assert not (rev==M).any() and np.array_equal(np.sort(rev),M)
print("Reconstruction SHA256, sorted little-endian uint64: pre-five",digest(U),
      "post-five",digest(U&~N),"certified post-five",digest(H&~N))
for k,universe in [("placed/oriented",U),("placed/reflection",word(M<rev)),
                   ("translated/oriented",bits[0]),("translated/reflection",bits[0]&word(
                       np.array([int(m)<(int(r)//(int(r)&-int(r))) for m,r in zip(M,rev)])))]:
    A=universe&~N; B=universe&N; C=A&H
    outside=A.bit_count()-46812; inside=B.bit_count()-2414
    print(k,"pre",universe.bit_count(),"new-five",B.bit_count(),"post",A.bit_count(),
          "certified post",C.bit_count(),"intersection range by size alone",
          (max(0,46812-(A&~H).bit_count()),min(46812,C.bit_count())) if outside>=0 else "incompatible")
    if min(outside,inside)<0:continue
    # If exactly 21 previous short five-class filters account for the difference,
    # each must fit both historical removal totals individually. Check whether
    # even their union can account for the required new-five overlap.
    ok=[v for v in fc if (v&A).bit_count()<=outside and (v&B).bit_count()<=inside]
    avail=0
    for v in ok:avail |= v
    upp=min((avail&B).bit_count(),sum(sorted(((v&B).bit_count() for v in ok),reverse=True)[:21]))
    print("  required old removals (outside,inside new five)",(outside,inside),
          "individually compatible short classes",len(ok),"upper bound old removals inside",upp,
          "consistent with this necessary test",upp>=inside)
print("Unconditional rule for a supplied historical mask: contains at least one of",
      sum(len({tuple(a+g*v for v in T) for g in range(1,56//S[-1]+1)
               for a in range(57-g*S[-1]) for T in (S,tuple(S[-1]-v for v in S[::-1]))})
          for S in certs),"specific six-index placements.")
for S,h in zip(certs,hits):
    w=h&~N
    others=0
    for T,v in zip(certs,hits):
        if T!=S:others |= v
    exclusive=w&~others
    ex=int(M[(exclusive&-exclusive).bit_length()-1]) if exclusive else 0
    print(S,"post-five frequency",w.bit_count(),"exclusive",exclusive.bit_count(),
          "example exclusive mask",tuple(i for i in range(57) if ex>>i&1))
```
