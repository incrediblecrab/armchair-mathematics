```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import base64, zlib, struct, subprocess

@lru_cache(None)
def primes(n):
    ps=[]; p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0: n//=p
        p+=1
    return tuple(ps+([n] if n>1 else []))

def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D: D[k]=x; return
        x^=D[k]

@lru_cache(None)
def sym(x,p):
    assert x
    v=0
    while x%p==0: x//=p; v^=1
    return v|((x%8//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))<<1)

@lru_cache(None)
def dual(rows,w):
    return tuple(m for m in range(1,1<<w) if all(not ((r&m).bit_count()&1) for r in rows))

@lru_cache(None)
def selmer(A,B):
    ps=sorted(set((2,)+primes(A)+primes(B)+primes(B-A)))
    gs=[(p,0) for p in ps if not A*B%p]+[(-1,1)]+[(p,1) for p in ps if not A*(B-A)%p]
    eq={}
    for p in ps:
        w=3 if p==2 else 2
        R=(0,4*A,4*B) if p==2 else (0,A,B)
        D={}
        for x,y in [(A*B,-A),(A,A*(A-B))]: insert(D,sym(x,p)|(sym(y,p)<<w))
        power=1
        while len(D)<w:
            for root in R:
                for u in ((1,3,5,7) if p==2 else range(1,p)):
                    a=root+power*u; b=a-R[1]; c=a-R[2]
                    if a and b and c:
                        s,t=sym(a,p),sym(b,p)
                        if s^t==sym(c,p): insert(D,s|(t<<w))
                        if len(D)==w: break
                if len(D)==w: break
            power*=p
            assert power<=16*p*p*(1+max(R)) or len(D)==w
        cols=[sym(g,p)<<(w*k) for g,k in gs]
        for m in dual(tuple(sorted(D.values())),2*w):
            insert(eq,sum((((m&c).bit_count()&1)<<j) for j,c in enumerate(cols)))
    return len(gs)-len(eq)-2

def root(x):
    x=F(x)
    if x<0: return None
    h=isqrt(x.numerator*x.denominator)
    return F(h,x.denominator) if h*h==x.numerator*x.denominator else None

@lru_cache(None)
def model(a,b):
    g=gcd(a,b); h=1
    for p in primes(g):
        while g%(p*p)==0: h*=p; g//=p*p
    return a//(h*h),b//(h*h),h*h

@lru_cache(None)
def torsx(A,B):
    # All finite rational torsion abscissae, using full rational 2-torsion
    # and Mazur (exponent 2,4,6 or 8).
    E=(0,A,B); ans=set(map(F,E)); cur={F(B)}
    for _ in range(2):
        nxt=set()
        for x in cur:
            s,t,u=[root(x-r) for r in E]
            if None in (s,t,u): continue
            for i,j in product((1,-1),repeat=2):
                z=x+s*i*t+s*j*u+i*j*t*u
                assert root(z*(z-A)*(z-B)) is not None
                nxt.add(z)
        ans.update(nxt); cur=nxt
    for p in (5,7,11,13,17,19,23,29,31,37,41):
        if A*B*(A-B)%p:
            cnt=p+1+sum((lambda t:0 if t==0 else 1 if t==1 else -1)(
                pow(x*(x-A)*(x-B)%p,(p-1)//2,p)) for x in range(p))
            if cnt%3: return tuple(ans)
    from sympy import Poly, symbols
    X=symbols('X')
    for v in Poly(3*X**4-4*(A+B)*X**3+6*A*B*X**2-(A*B)**2,X).ground_roots():
        x=F(int(v.p),int(v.q))
        if root(x*(x-A)*(x-B)) is None: continue
        ans.add(x)
        for r in E:
            s,t=[n for n in E if n!=r]
            ans.add(r+F((r-s)*(r-t),x-r))
    return tuple(ans)

@lru_cache(None)
def best(s,d):
    bits=[root(1+n*s) is not None for n in range(d-56,57)]
    return max(sum(bits[i:i+57]) for i in range(57-d))

four=[]; six=[]; exceptions=[]
for b,c,d in combinations(range(1,57),3):
    A,B,H=model(d*(c-b),c*(d-b))
    if selmer(A,B)!=0: continue
    for x in torsx(A,B):
        s=(F(x*H,c*d)-1)/b
        if s and all(root(1+n*s) is not None for n in (b,c,d)):
            assert best(s,d)<13
    four.append((b,c,d))
assert len(four)==441
# Center a symmetric sextuple, doubling the coordinate to stay integral.
# T=2a/q+d, Z=T^2. E1 has roots L,M,H; E2 has roots -MH,-LH,-LM
# with abscissa -LMH/Z. Nonconstant positive-square realizations have Z>H.
for d in range(5,57):
    for b,c in combinations(range(1,(d+1)//2),2):
        S=(0,b,c,d-c,d-b,d)
        L,M,H=(d-2*c)**2,(d-2*b)**2,d*d
        allowed=None
        for mode,(a0,a1,a2) in enumerate(((L,M,H),(-M*H,-L*H,-L*M))):
            A,B,k=model(a1-a0,a2-a0)
            if selmer(A,B)!=0: continue
            ts=set()
            for v in torsx(A,B):
                x=v*k+a0
                if mode and x==0: continue
                z=x if mode==0 else F(-L*M*H,x)
                t=root(z)
                if t is not None and t>d: ts.update((t,-t))
            allowed=ts if allowed is None else allowed&ts
            if not allowed: break
        if allowed is None: continue
        ok=True
        for t in allowed:
            s=F(2,t-d)
            if all(root(1+n*s) is not None for n in S):
                h=best(s,d); exceptions.append((S,str(s),h)); ok &= h<13
        if ok: six.append((b,c,d))
print("Oriented four cuts, symmetric six cuts, primitive symmetric six cuts:",
      len(four),len(six),sum(gcd(b,gcd(c,d))==1 for b,c,d in six),
      "finite nonconstant six witnesses:",len(exceptions),
      "max window for such witnesses:",max((h for _,_,h in exceptions),default=None),flush=True)

strong=struct.iter_unpack("<Q",zlib.decompress(base64.b85decode(
    "c-ke$F=_%q7zWVq8%O=Y6-Ktua<b8ofW;yNQcm0f4Q?U911up2nN5*MNFj)gm8Hj+B7)v30jtOB2Txg7=m(=!@{5_;FvtX7Fv_<c(4H7UNw!5tZQi)hm`YNyGgRm$b9O9aZQiks0WG^iTEg%+K<X_%u|qn~RKV%q>u+UwW3fkZ@4{Mp77>9zuV^G^IQzt|Jlmc-qU#z87vW<K+*QJn`XI`jBafF*S)OcGW24#pmgppBGs}6vn14q9CZY")))
st={m for m, in strong}
assert len(st)==26
Path("st").write_text(" ".join(map(str,sorted(st))))
for filename,rows in [("four",four),("six",six)]:
    Path(filename).write_text("".join("%d %d %d\n"%t for t in rows))
cpp=r'''
#include <cstdio>
#include <cstdint>
#include <set>
using U=unsigned long long;
U ban[57][57][57],cat[3][114],hist[2][16],num[2][16];
bool six[57][57][57];std::set<U> st;
int cnt[3],ix[13];FILE *out;
void seed(int h,const int*s,int n){
 int span=s[n-1];
 for(int r=0;r<2;r++)for(int t=0;t+span<57;t++){
  U m=0;for(int j=0;j<n;j++)m|=1ULL<<(t+(r?span-s[j]:s[j]));
  cat[h][cnt[h]++]=m;
 }
}
void leaf(U m){
 int span=ix[12];U rev=0;
 for(int j=0;j<13;j++)rev|=1ULL<<(span-ix[j]);
 if(m>rev)return;
 int h=st.count(m),cut=0;
 for(int k=0;k<3;k++)for(int j=0;j<cnt[k];j++)
   if((m&cat[k][j])==cat[k][j]){cut|=1<<k;break;}
 for(int j=5;j<13&&cut<8;j++)for(int i=0;i<=j-5&&cut<8;i++){
   int d=ix[j]-ix[i]; U half=0;
   for(int k=i+1;k<j&&2*(ix[k]-ix[i])<d;k++){
     int c=ix[k]-ix[i]; if(!(m>>(ix[j]-c)&1))continue;
     for(U u=half;u;u&=u-1)if(six[__builtin_ctzll(u)][c][d]){cut|=8;break;}
     half|=1ULL<<c;
   }
 }
 num[h][cut]++;hist[h][cut]+=(57-span)*(1+(m!=rev));
 if(h&&!cut)fprintf(out,"%llu\n",m);
}
void dfs(int k,U mask,U avail){
 if(k==13){leaf(mask);return;}
 while(__builtin_popcountll(avail)>=13-k){
   int v=__builtin_ctzll(avail);avail&=avail-1;
   U w=avail;
   for(int i=0;i<k-1;i++)for(int j=i+1;j<k;j++)w&=~ban[ix[i]][ix[j]][v];
   ix[k]=v;
   if(__builtin_popcountll(w)>=12-k)dfs(k+1,mask|(1ULL<<v),w);
 }
}
int main(){
 int b,c,d;U m;FILE *f=fopen("four","r");
 while(fscanf(f,"%d%d%d",&b,&c,&d)==3)for(int a=0;a+d<57;a++)ban[a][a+b][a+c]|=1ULL<<(a+d);
 fclose(f);f=fopen("six","r");while(fscanf(f,"%d%d%d",&b,&c,&d)==3)six[b][c][d]=1;
 fclose(f);f=fopen("st","r");while(fscanf(f,"%llu",&m)==1)st.insert(m);fclose(f);
 int a0[]={0,1,3,11,22,25,32,36},a1[]={0,1,2,11,17,35},a2[]={0,1,11,13,30,45};
 seed(0,a0,8);seed(1,a1,6);seed(2,a2,6);out=fopen("remain","w");
 dfs(1,1,(1ULL<<57)-2);fclose(out);
 puts("no-duplicate-bound-one flag; named/symmetric cut mask (1,2,4,8); canonical; placements");
 for(int h=0;h<2;h++)for(int k=0;k<16;k++)if(num[h][k])printf("%d %d %llu %llu\n",h,k,num[h][k],hist[h][k]);
}
'''
Path("main.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-mpopcnt","main.cpp","-o","run"],check=True)
subprocess.run(["./run"],check=True)
remain=list(map(int,Path("remain").read_text().split()))
print("No-duplicate-bound-one masks surviving these overlaps:",remain)
freq=Counter()
for m in remain:
    ns=[i for i in range(57) if (m>>i)&1]
    shapes=set()
    for S in combinations(ns,5):
        d=S[-1]-S[0]
        if d<=18:
            shapes.add(min(tuple(i-S[0] for i in S),tuple(S[-1]-i for i in reversed(S))))
    assert shapes
    for s in shapes: freq[s]+=2*(57-ns[-1])
print("Leading short five-blocks by distinct remaining placements:",freq.most_common(16))
```
