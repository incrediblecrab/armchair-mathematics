```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd,prod,comb
from pathlib import Path
from collections import Counter
import base64,zlib,tempfile,subprocess,heapq
import numpy as np

packed="c-jTQ0k)zb006*;fPjQTNJL~>N@iAkD%b9RvYi1L1P}p)0b&5>ASZw_zzV=55GAN2kP1i#wi?t1m>t+V;10kI;NU@b2A3Z60~i7r5(rl?Kfo)3^ak$_SbrJB8DSY0nW(Z#WlCqpX4YlxIUA>JnzLujV#?A7A_6gmq=1w|+CyGKsiCT&-oe_!V+-30yiV{D;VZ%ThUp8xE5ZyBj+j8qA?uM#$hW8;(Kw@LLTN#t73UmNfw{yRg~b+^8tXka2kblC4!8^WGU8#v;f}8}p8xP8;rPwD%9YKv%WadpHg7{77eXt-B-v;pYN8LM_GH%(*O5~o!%V`1+#;FZ<h78$l`=(zp_Qe|QPWV{Qg^1lr%j;kNY4}PXF5juTv(wQubFgACZ><9ZkX-Zp=ZsNbrZWK_F7r|72FiU7Rnbs6d@L4;$qLG=ceQK!uLJ*S3X33P5k!Z_l3{@Ho|Rezv<&9q|LmF(u?XSWFyo`=uVi6u!Css;xvoyDK4?Bno_l;pUU=G$+p^s>M&K!qndtF_tFGuN9iWnMi~}W2W75mH!62m{-KUfb&9G>>iky2qQbweowjb?Hc{83HaG2G`m*TotJ_a~UW|L0Lp06Xv|sD~tbg0nV!PFze|wjl|GMMi+MhqJzWMzJ|Drv)"
cpp=r'''
#include <bits/stdc++.h>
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
int C[57][6];
int key(int *a){int r=1;for(int j=1;j<=5;j++)r+=C[a[j]-a[0]-1][j];return r;}
int main(int argc,char**argv){
 if(argc==1){unsigned char s[4]={};while(fread(s+1,1,3,stdin)==3){
 for(int g=1;g*s[3]<=56;g++)for(int a=0;a+g*s[3]<=56;a++)for(int r=0;r<2;r++){
 array<int,4> v;for(int j=0;j<4;j++)v[j]=a+g*(r?s[3]-s[j]:s[j]);sort(v.begin(),v.end());
 do{bad[v[0]][v[1]][v[2]]|=1ULL<<v[3];}while(next_permutation(v.begin(),v.end()));}}
 dfs(0,0,(1ULL<<57)-1);return 0;}
 for(int i=0;i<=56;i++){C[i][0]=1;for(int j=1;j<=min(5,i);j++)C[i][j]=(i==j?1:C[i-1][j-1]+C[i-1][j]);}
 int K=C[56][5]+1;vector<int>id(K),stamp(K),score(K);int a[13]={},b[6],c[6];
 for(a[5]=5;a[5]<=56;a[5]++)for(a[4]=4;a[4]<a[5];a[4]++)for(a[3]=3;a[3]<a[4];a[3]++)
 for(a[2]=2;a[2]<a[3];a[2]++)for(a[1]=1;a[1]<a[2];a[1]++){
 int g=0,u=0;for(int j=0;j<6;j++){g=gcd(g,a[j]);u|=1<<(a[j]%7);}
 for(int j=0;j<6;j++){b[j]=a[j]/g;c[j]=(a[5]-a[5-j])/g;}
 if(__builtin_popcount(u)!=6){u=0;for(int v:b)u|=1<<(v%7);if(__builtin_popcount(u)!=6)continue;}
 id[key(a)]=key(lexicographical_compare(c,c+6,b,b+6)?c:b);}
 vector<array<int,6>>sub;
 for(int z=0;z<8192;z++)if(__builtin_popcount((unsigned)z)==6){array<int,6>s;int k=0;for(int j=0;j<13;j++)if(z>>j&1)s[k++]=j;sub.push_back(s);}
 int group=0,nempty=0;U m;
 while(fread(&m,8,1,stdin)==1){group++;int k=0;while(m){a[k++]=__builtin_ctzll(m);m&=m-1;}assert(k==13);
 bool any=false;for(auto&s:sub){for(int j=0;j<6;j++)b[j]=a[s[j]];int h=id[key(b)];if(h&&stamp[h]!=group){any=true;stamp[h]=group;score[h]++;}}nempty+=!any;}
 fprintf(stderr,"masks admitting no eligible normalized sextuple: %d\n",nempty);fwrite(score.data(),4,K,stdout);
}
'''
def places(S):
    D=S[-1]
    return {tuple(a+g*i for i in t) for t in (S,tuple(D-i for i in S[::-1]))
            for g in range(1,56//D+1) for a in range(57-g*D)}
def decode(k):
    k-=1;s=[]
    for j in range(5,0,-1):
        a=j-1
        while comb(a+1,j)<=k:a+=1
        k-=comb(a,j);s.append(a+1)
    return (0,*reversed(s))
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(cpp);exe=str(p/"s")
    subprocess.run(["g++","-O3","-std=c++17",str(p/"s.cpp"),"-o",exe],check=True)
    M=np.frombuffer(subprocess.run([exe],input=zlib.decompress(base64.b85decode(packed)),capture_output=True,check=True).stdout,np.uint64)
    keep=np.ones(len(M),bool)
    for t in places((0,3,4,10,13)):
        m=sum(1<<v for v in t);keep&=((M&m)!=m)
    M=M[keep];assert len(M)==94382
    score=np.frombuffer(subprocess.run([exe,"s"],input=M.tobytes(),stdout=subprocess.PIPE,check=True).stdout,np.int32)
heap=[(-int(score[h]),int(h)) for h in np.flatnonzero(score)];heapq.heapify(heap)
bits=[int.from_bytes(np.packbits(((M>>i)&1).astype(np.uint8),bitorder="little").tobytes(),"little") for i in range(57)]
@lru_cache(None)
def incidence(S):
    v=0
    for t in places(S):
        u=bits[t[0]]
        for x in t[1:]:u&=bits[x]
        v|=u
    return v

@lru_cache(None)
def fac(n):
    n=abs(n);p=2;a=[]
    while p*p<=n:
        if n%p==0:
            a.append(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    return tuple(a+([n] if n>1 else []))
def sc(x,p):
    assert x
    if not p:return int(x<0)
    v=0
    while x%p==0:x//=p;v^=1
    if p==2:return 4*v+int(x%8 in (3,7))+2*int(x%8 in (3,5))
    return 2*v+int(pow(x%p,(p-1)//2,p)!=1)
def dual(c,p):
    if not p:return c
    if p==2:return c&1|(c&2)<<1|(c&4)>>1
    v=c>>1
    return v+2*((c&1)^(v*(p%4==3)))
def ins(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:B[k]=v;return True
        v^=B[k]
def desc(S):
    L=prod(S[1:]);e=tuple(-L//v for v in S[1:])
    P=sorted({2}.union(*(fac(a-b) for a,b in combinations(e,2))))
    gs=[-1]+P;w=len(gs);B={};log=[]
    for p in [0]+P:
        gs0=[sc(x,p) for x in gs];A={};target=2 if p==0 else 6 if p==2 else 4
        def add(c):
            if not ins(A,sum(v<<(3*i) for i,v in enumerate(c))):return
            ds=[dual(v^c[-1],p) for v in c[:-1]]
            ins(B,sum((((s&d).bit_count()&1)<<(j+i*w)) for i,d in enumerate(ds) for j,s in enumerate(gs0)))
        for j,b in enumerate(e):
            c=[sc(b-a,p) if a!=b else 0 for a in e]
            for i in range(5):
                if i!=j:c[j]^=c[i]
            add(c)
        if p:
            for k in range(-2,32):
                if len(A)==target:break
                d=p**max(0,-2*k);u0=p**abs(k)
                for b in e:
                    if len(A)==target:break
                    for u in range(1,16 if p==2 else 2*p):
                        if not u%p:continue
                        a=[(b-z)*d+u0*u for z in e]
                        if 0 in a:continue
                        c=[sc(x,p) for x in a]
                        if not(c[0]^c[1]^c[2]^c[3]^c[4]):add(c)
                        if len(A)==target:break
        assert len(A)<=target
        log.append((p,len(A),len(B)))
    return 4*(w-1)-len(B),4*w,log
def jet(S):
    c=[sum(prod(a) for a in combinations(S,k)) for k in range(7)]
    h=Fraction(c[1],2);j=(c[2]-h*h)/2;k=(c[3]-2*h*j)/2
    d=(c[4]-j*j-2*h*k,c[5]-2*j*k,c[6]-k*k)
    if d[:2]==(0,0):return d,None
    A=d[0]/d[2];B=(d[1]-h*d[0])/d[2];v=0
    while A.numerator%7==B.numerator%7==0:A/=7;B/=7;v+=1
    return d,(v,*[z.numerator*pow(z.denominator,-1,7)%7 for z in (A,B)])
live=(1<<len(M))-1;passes=[];first=True
for trial in range(1,31):
    while heap:
        m,h=heapq.heappop(heap);S=decode(h)
        cover=incidence(S)&live;n=cover.bit_count()
        assert n<=-m
        if n==-m:break
        heapq.heappush(heap,(-n,h))
    R,cols,detail=desc(S);d,J=jet(S)
    passed=R==0 or (R==1 and J is not None and J[1]!=0)
    if passed:
        live^=cover;passes.append((S,n))
        if first:
            print("First pass certificate:",S,"2-descent columns",cols,"(place,image rows,cumulative independent constraints)",detail,"f-h^2 descending coeffs",d,"jet",J,flush=True)
            first=False
    print(trial,S,"initial",int(score[h]),"uncovered",n,"rank bound",R,"(valuation,L0,L1)",J,"removed",n if passed else 0,flush=True)
print("Distinct oriented superset coverage:",len(M)-live.bit_count(),"/",len(M),"surviving",live.bit_count(),"; successful classes",passes)
print("If all 46812 historical masks are distinct oriented members of this superset, guaranteed intersection >=",max(0,46812-live.bit_count()))
```
