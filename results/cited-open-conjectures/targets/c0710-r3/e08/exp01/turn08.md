```python
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt
import base64,zlib,subprocess

# Count distinct 13-sets actually covered, merging translated, reflected and
# dilated copies. Also measure support in a cohort with an explicit positive-q
# witness for EVERY four-subset, independent of the missing historical tables.
blob='c-jTQ0k)zb006*;h=7DbNJM04N@iAkD!1-`vYi1L1TY6V0;m852804y0$zby03pFvfkp$p1A7bX0UR9YdT<`VFoH3FZ~@C5JR?Xi@Op#qFM}w<G-EvDbymwvs!W^A*v$9YG-vaYJz^G9mfkSO5D|z=NEl=l6bi})svT?$JbLKQ@G`@DgwF)y3#JeJd~-x|%yP<e<8tToValf^f22IE`TL6sh6qK3BPP&BBEChHLTZon0l5zO5p@BbCp69|+|cre?g_<D!DJy#p=@E=!urC8BCeR!m<qg6m^Zi<SRHWV@UF$S!>5491&2GnM!dZ6bH#sOLM7pv)P_h)bW4mUwkK{NZ6JOk{Y-|1Op!cRS}MvKs*bd2sp;t6(!)U83+-llP4xMt@mDfka#KoIx=@B#PKoh76OQSQnKRoD%w5<pvN5ttV%Imjt!(+X;dWz&%@8*sZI&;u9IuaDv|OIJ>bO30GxGMvPYdrJ{4Z5?TS;HJx$=)%_<9%W!(6xbdj1JD2yKN9!c4->!bcHS*#xOCayLnPlkP5$4|$5ROR|5-ah2iU*34VGY}=@sN$IO{Pjy~Z_%;6B^sBZ{eTce!Y5y_y&$yR4t)}~${<pVj|47z->~XdJ=Z;_3{#-Zo*YqC}2|dF'
raw=zlib.decompress(base64.b85decode(blob))
prim=[tuple(raw[i:i+3]) for i in range(0,len(raw),3)]
cuts={tuple(d*x for x in z) for z in prim for d in range(1,56//z[-1]+1)}
assert len(cuts)==419 and sum(57-k for i,j,k in cuts)==8612
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
def add(P,Q,u,v):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=F(3*x*x-2*(u+v)*x+u*v,2*y)
    else:m=F(w-y,z-x)
    h=m*m+u+v-x-z
    return h,m*(x-h)-y
def square(n):return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def extra(u,v):
    found=[]
    for d in (1,2,3):
        d2=d*d
        for a in range(min(v*d2+1000,12000)+1):
            if gcd(a,d)!=1:continue
            n=a*(a-u*d2)*(a-v*d2)
            if n>0 and square(n):
                found.append((F(a,d2),F(isqrt(n),d**3)))
                if len(found)==16:return found
    return found
def witness(i,j,k):
    s=sp(gcd(k*(j-i),j*(k-i))); s2=s*s
    u,v=k*(j-i)//s2,j*(k-i)//s2
    P=F(j*k,s2),F(-i*j*k,s**3)
    def test(Q):
        if Q is None:t=F(0)
        elif Q[0]==P[0]:return
        else:t=F(i*j*k,j*k-s2*Q[0])
        if t>0:return
        z=[h*t.denominator-t.numerator for h in (0,i,j,k)]
        if all(square(z[-1]*w) for w in z):return t
    U=add(P,P,u,v); R=P
    for _ in range(12):
        R=add(R,U,u,v)
        t=test(R)
        if t is not None:return t
        if R==P:break
    for V in extra(u,v):
        D=add(V,V,u,v)
        R=P; S=P
        for _ in range(4):
            R=add(R,D,u,v)
            S=add(S,(D[0],-D[1]) if D else None,u,v)
            for Q in (R,S):
                t=test(Q)
                if t is not None:return t
    return None

witnesses={}; missing=[]; allsh=list(combinations(range(1,57),3))
for z in allsh:
    d=gcd(*z); key=tuple(x//d for x in z)
    if key not in witnesses:
        witnesses[key]=None if key in cuts else witness(*key)
    if witnesses[key] is None:missing.append(z)
five=(0,1,12,23,24); six=(0,1,2,4,7,13)
print("Four-shapes: explicit positive-q witness / certified cut / neither:",
      len(allsh)-len(missing),len(cuts),len(missing)-len(cuts),flush=True)
for J in (five,six):
    w=[]
    for A in combinations(J,4):
        z=tuple(h-A[0] for h in A[1:]);d=gcd(*z)
        t=witnesses[tuple(h//d for h in z)]
        w.append((A, str(A[0]+d*t) if t is not None else "unknown"))
    print("Explicit four-subset slopes for",J,":",w,flush=True)

def masks(J,ds,reflect=True):
    out=set()
    for I in (J,tuple(J[-1]-x for x in reversed(J))) if reflect else (J,):
        for d in ds:
            for a in range(57-d*I[-1]):
                out.add(sum(1<<(a+d*x) for x in I))
    return out
old=[(0,2,9,10,27,34),(0,3,5,27,30,35),(0,10,15,18,25,42),
     (0,16,17,18,25,50),(0,18,25,26,27,50),(0,1,11,13,30,45),
     (0,2,11,15,24,26)]
families=[set.union(*(masks(J,range(1,57//J[-1]+1)) for J in old)),
          masks(five,[1]),masks(five,[2]),masks(six,range(1,5))]
cpp=r'''
#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<vector>
using M=uint64_t;
M ban[57][57][57],miss[57][57][57],mask;
std::vector<M> fam[4];int sel[13];
long long ct[2][2][8][2];
void tally(){
 bool ok=true;
 for(int k=2;k<12&&ok;k++)for(int j=1;j<k&&ok;j++)for(int i=0;i<j;i++)
    if(miss[sel[i]][sel[j]][sel[k]]&mask){ok=false;break;}
 int old=0,flags=0;
 for(int j=0;j<4;j++)for(M z:fam[j])if((mask&z)==z){
    if(j==0)old=1;else flags|=1<<(j-1);break;
 }
 ++ct[old][ok][flags][0];ct[old][ok][flags][1]+=57-sel[12];
}
void dfs(int d,M cand){
 int need=13-d,cnt=__builtin_popcountll(cand);
 while(cnt>=need){
    M b=cand&-cand;int n=__builtin_ctzll(b);cand^=b;--cnt;
    sel[d]=n;
    if(need==1){mask^=b;tally();mask^=b;continue;}
    M c=cand;
    for(int j=1;j<d&&c;j++)for(int i=0;i<j;i++)c&=~ban[sel[i]][sel[j]][n];
    if(__builtin_popcountll(c)>=need-1){mask^=b;dfs(d+1,c);mask^=b;}
 }
}
int main(){
 for(int g=0;g<2;g++){
   int n;if(scanf("%d",&n)!=1)return 1;
   while(n--){int i,j,k;if(scanf("%d%d%d",&i,&j,&k)!=3)return 1;
     for(int a=0;a+k<57;a++)(g?miss:ban)[a][a+i][a+j]|=M(1)<<(a+k);}
 }
 for(int j=0;j<4;j++){
  int n;if(scanf("%d",&n)!=1)return 1;
  while(n--){unsigned long long z;if(scanf("%llu",&z)!=1)return 1;fam[j].push_back(z);}
 }
 mask=1;sel[0]=0;dfs(1,(M(1)<<57)-2);
 for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int f=0;f<8;f++)
  printf("%d %d %d %lld %lld\n",a,b,f,ct[a][b][f][0],ct[a][b][f][1]);
}
'''
open("m.cpp","w").write(cpp)
subprocess.run(["g++","-O3","-mpopcnt","m.cpp","-o","m"],check=True)
inputs=""
for ls in (cuts,missing):
    inputs+=str(len(ls))+"\n"+"".join("%d %d %d\n"%c for c in ls)
for fs in families:inputs+=str(len(fs))+"\n"+"".join(f"{z}\n" for z in fs)
r=subprocess.run(["./m"],input=inputs,text=True,capture_output=True,check=True)
rows=[tuple(map(int,l.split())) for l in r.stdout.splitlines()]
print("Seed occurrences available (old group,five d=1,five d=2,six all embeddings):",
      list(map(len,families)))
for label,require_no_old,require_wit in [("four-cut survivors",0,0),("also passes named cuts",1,0),
                                        ("also has every four witnessed",1,1)]:
    rr=[z for z in rows if not(require_no_old and z[0]) and (not require_wit or z[1])]
    def count(fun):
        return tuple(sum(z[k] for z in rr if fun(z[2])) for k in (3,4))
    print(label,": (anchored, all placements)",
          {n:count(f) for n,f in [("cohort",lambda x:True),("five d=1",lambda x:x&1),
              ("five d=2",lambda x:x&2),("five either",lambda x:x&3),("six",lambda x:x&4),
              ("both shapes",lambda x:(x&3) and (x&4)),("total excluded",bool)]})

# Shorter, exact height certificate for the leading curve: test whether a small
# multiple already certifies log(4)<2*hhat(G)<log(5), without floating point.
X,Z=-33,1
for k in range(1,5):
    X,Z=(X*X+198*Z*Z)**2,4*X*Z*(X+66*Z)*(X-3*Z)
    g=gcd(X,Z);X//=g;Z//=g
    h=max(abs(X),abs(Z));K=4**k
    if 20738916*4**(3*K)<h**3 and h**3*39601<5**(3*K):
        print("Compact height certificate: k, H(z(2^k G)), 4^(3K)*lo < H^3 < 5^(3K)/hi:",k,h)
        break
assert 4**30>67**3*20738916*39601
```
