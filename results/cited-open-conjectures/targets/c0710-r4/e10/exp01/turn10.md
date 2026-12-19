```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd, prod
import base64,zlib,tempfile,subprocess
from pathlib import Path
import numpy as np

packed="c-jTQ0k)zb006*;fPjQTNJL~>N@iAkD%b9RvYi1L1P}p)0b&5>ASZw_zzV=55GAN2kP1i#wi?t1m>t+V;10kI;NU@b2A3Z60~i7r5(rl?Kfo)3^ak$_SbrJB8DSY0nW(Z#WlCqpX4YlxIUA>JnzLujV#?A7A_6gmq=1w|+CyGKsiCT&-oe_!V+-30yiV{D;VZ%ThUp8xE5ZyBj+j8qA?uM#$hW8;(Kw@LLTN#t73UmNfw{yRg~b+^8tXka2kblC4!8^WGU8#v;f}8}p8xP8;rPwD%9YKv%WadpHg7{77eXt-B-v;pYN8LM_GH%(*O5~o!%V`1+#;FZ<h78$l`=(zp_Qe|QPWV{Qg^1lr%j;kNY4}PXF5juTv(wQubFgACZ><9ZkX-Zp=ZsNbrZWK_F7r|72FiU7Rnbs6d@L4;$qLG=ceQK!uLJ*S3X33P5k!Z_l3{@Ho|Rezv<&9q|LmF(u?XSWFyo`=uVi6u!Css;xvoyDK4?Bno_l;pUU=G$+p^s>M&K!qndtF_tFGuN9iWnMi~}W2W75mH!62m{-KUfb&9G>>iky2qQbweowjb?Hc{83HaG2G`m*TotJ_a~UW|L0Lp06Xv|sD~tbg0nV!PFze|wjl|GMMi+MhqJzWMzJ|Drv)"
raw=zlib.decompress(base64.b85decode(packed))
F={(0,*raw[i:i+3]) for i in range(0,len(raw),3)}
certs=[(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
       (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
       (0,1,2,12,53,55),(0,1,11,30,41,52)]
def can(S):
    g=gcd(*(i-S[0] for i in S))
    T=tuple((i-S[0])//g for i in S)
    return min(T,tuple(T[-1]-v for v in T[::-1]))
def placements(S):
    D=S[-1]
    return {sum(1<<(a+g*v) for v in T)
            for T in (S,tuple(D-v for v in S[::-1]))
            for g in range(1,56//D+1) for a in range(57-g*D)}
def cut(M,S):
    r=np.zeros(len(M),bool)
    for m in placements(S):r|=((M&m)==m)
    return r
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
using namespace std;using U=uint64_t;
U bad[57][57][57];int sp[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54},t[13];
void dfs(int d,U m,U av){
 if(d==13){fwrite(&m,8,1,stdout);return;}
 int ix[]={0,12,1,11,2,10,3,9,4,8,5,7,6},k=ix[d],l=0,h=56;
 for(int j=0;j<d;j++){int i=ix[j];if(i<k)l=max(l,t[i]+sp[k-i+1]);else h=min(h,t[i]-sp[i-k+1]);}
 if(l>h)return;U b=av&((2ULL<<h)-(1ULL<<l));
 while(b){int x=__builtin_ctzll(b);b&=b-1;U a=av&~(1ULL<<x);
 for(int j=0;j<d;j++)for(int i=0;i<j;i++)a&=~bad[x][t[ix[j]]][t[ix[i]]];
 t[k]=x;dfs(d+1,m|(1ULL<<x),a);}
}
int main(){unsigned char s[4]={};while(fread(s+1,1,3,stdin)==3){
 for(int g=1;g*s[3]<=56;g++)for(int a=0;a+g*s[3]<=56;a++)for(int r=0;r<2;r++){
 array<int,4> v;for(int j=0;j<4;j++)v[j]=a+g*(r?s[3]-s[j]:s[j]);sort(v.begin(),v.end());
 do{bad[v[0]][v[1]][v[2]]|=1ULL<<v[3];}while(next_permutation(v.begin(),v.end()));}}
 dfs(0,0,(1ULL<<57)-1);}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"m.cpp").write_text(cpp);exe=str(p/"m")
    subprocess.run(["g++","-O3","-std=c++17",str(p/"m.cpp"),"-o",exe],check=True)
    M=np.frombuffer(subprocess.run([exe],input=raw,capture_output=True,check=True).stdout,np.uint64)
new=cut(M,(0,3,4,10,13))
covered=np.logical_or.reduce([cut(M,S) for S in certs])
A=M[covered & ~new]
assert len(A)==26266
print("Successful-class placements:",[len(placements(S)) for S in certs],
      "distinct",len(set.union(*(placements(S) for S in certs))))

five=sorted({can((0,)+s) for s in combinations(range(1,19),4)})
five=[S for S in five if not any(can(I) in F for I in combinations(S,4))]
@lru_cache(None)
def fingerprint(T):
    L=prod(T[1:]);e=tuple(-L//i for i in T[1:])
    a,b,c=e
    j=Fraction(256*((a-b)**2+(a-b)*(b-c)+(b-c)**2)**3,((a-b)*(b-c)*(a-c))**2)
    tr=[]
    for p in (59,61,67,71,73,79):
        tr.append(-sum(0 if (h:=prod(x-r for r in e)%p)==0 else 1 if pow(h,(p-1)//2,p)==1 else -1 for x in range(p)))
    return j,tuple(tr)
pool=[];stats=Counter()
for S in five:
    ps=[fingerprint(can(I)) for I in combinations(S,4)]
    samej=len({v[0] for v in ps})<5
    sametr=len({v[1] for v in ps})<5
    stats[samej,sametr]+=1
    if samej or sametr:pool.append(S)
print("Five-class possible pairing signatures (equal j, equal traces):",dict(stats))
pc=np.logical_or.reduce([cut(M,S) for S in pool])
print("If all possible pairings were cuts (diagnostic only): pre/post-new masks",
      int((~pc).sum()),int((~pc&~new).sum()),"certified-six masks left",int((covered&~pc&~new).sum()))

# Give a bound which does not guess the identities of the previous
# 21 five-pattern filters. Restrict to a subset of the covered masks
# where no single short five-class has too much incidence.
inc=np.zeros((len(five),len(A)),dtype=bool)
for j,S in enumerate(five):inc[j]=cut(A,S)
freq=inc.sum(axis=1)
assert (inc.sum(axis=0)>0).all()
def bound(allow):
    h=inc[:,allow].sum(axis=1)
    return int(allow.sum()-sum(sorted(h,reverse=True)[:21]))
best=(0,None)
for n in (3,5,8,10,12,15,18,21,24,30,36,45,55,70,90,120,160):
    cnt=inc[np.argsort(freq)[-n:]].sum(axis=0)
    for k in range(min(7,n)+1):
        mask=cnt<=k
        b=bound(mask)
        if b>best[0]:best=(b,(n,k,int(mask.sum())))
print("Lower bound after ANY 21 short five-class cuts, on reconstructed universe:",best,flush=True)

# Fractional maximum-coverage relaxation, with identical incidence columns
# merged. A feasible dual vector gives an integer-checkable lower bound
# even if the historical classes have not been identified.
from scipy.sparse import csr_matrix,hstack,vstack,eye
from scipy.optimize import linprog
Q,mult=np.unique(np.packbits(inc.T,axis=1),axis=0,return_counts=True)
H=csr_matrix(np.unpackbits(Q,axis=1,count=len(five)).astype(float))
u,v=H.shape
ineq=vstack([hstack([-H,eye(u)]),csr_matrix(np.r_[np.ones(v),np.zeros(u)][None,:])],format="csr")
res=linprog(np.r_[np.zeros(v),-mult],A_ub=ineq,b_ub=np.r_[np.zeros(u),21.],
            bounds=(0,1),method="highs",options={"time_limit":100.0})
print("Coverage relaxation, distinct incidence signatures",u,"status",res.status,flush=True)
if res.success:
    # Each signature gets an integer weight in [0,1000*multiplicity].
    W=np.clip(np.rint(-res.ineqlin.marginals[:u]*1000).astype(np.int64),0,1000*mult)
    capacities=np.asarray(H.astype(np.int64).T@W).ravel()
    top=sorted(map(int,capacities),reverse=True)[:21]
    num=int(W.sum())-sum(top)
    print("Exact any-21 bound: total milliweight",int(W.sum()),"21 largest capacities",top,
          "=> at least",(num+999)//1000,"distinct oriented certified-six masks survive those cuts.")
```
