```python
# Self-contained: the sandbox does not preserve modules between turns.
from functools import lru_cache as cache
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import tempfile, subprocess, shutil, time
from sympy import factorint, primerange

@cache(None)
def primes(n): return tuple(map(int,factorint(n)))
@cache(None)
def qr(p): return {i*i%p for i in range(1,p)}
def sc(n,p):
    assert n
    v=0
    while n%p==0: n//=p; v^=1
    if p==2: return v | ({1:0,3:3,5:2,7:1}[n%8]<<1)
    return v | (2*(n%p not in qr(p)))
def pc(a,b,p): return sc(a,p) | (sc(b,p)<<(3 if p==2 else 2))
def rank(rows):
    piv={}
    for n in rows:
        while n:
            k=n.bit_length()-1
            if k not in piv: piv[k]=n; break
            n^=piv[k]
    return len(piv)
@cache(None)
def descent(s,t):
    A=set(primes(s*t)); B=set(primes(s*(t-s)))
    basis=[(-1,-1)]+[(p,1) for p in sorted(A)]+[(1,p) for p in sorted(B)]
    rows=[]
    for p in sorted(A|B|{2}):
        loc={0}; goal=8 if p==2 else 4
        def add(c):
            if c not in loc: loc.update([v^c for v in loc])
        for a,b in [(s*t,s),(-s,-s*(t-s)),(-t,s-t)]: add(pc(a,b,p))
        for k in range(12):
            if len(loc)==goal: break
            for r in (0,-s,-t):
                if len(loc)==goal: break
                for j in range(1,9 if p==2 else p):
                    if j%p==0: continue
                    u=r+j*p**k; z=u*(u+s)*(u+t)
                    if z and sc(z,p)==0:
                        add(pc(u,u+s,p))
                        if len(loc)==goal: break
        if len(loc)!=goal: continue
        codes=[pc(a,b,p) for a,b in basis]
        for h in range(1,64 if p==2 else 16):
            if all((c&h).bit_count()%2==0 for c in loc):
                rows.append(sum(((c&h).bit_count()%2)<<j for j,c in enumerate(codes)))
    return len(basis)-rank(rows)-2
@cache(None)
def tb(s,t):
    g=0
    for p in map(int,primerange(5,100)):
        if s*t*(t-s)%p==0: continue
        n=1
        for u in range(p):
            z=u*(u+s)*(u+t)%p
            n+=1 if not z else 2*(z in qr(p))
        g=gcd(g,n)
        if g==4: break
    return g

# Exact rank of the anchor curve: two independent points modulo torsion.
anchor=(1,2704)
def sf(z):
    out=-1 if z<0 else 1
    for p,k in factorint(abs(z)).items():
        if k%2: out*=int(p)
    return out
span={(1,1)}
for u,y in [(-1,0),(52,2756),(-4,180),(-2500,35700)]:
    if u==52: y=52*53
    assert y*y==u*(u+1)*(u+2704)
    a,b=(-1,-2703) if u==-1 else (sf(u),sf(u+1))
    span.update([(sf(c*a),sf(d*b)) for c,d in span])
    print("anchor E, u, Kummer pair, cumulative dimension:",u,(a,b),len(span).bit_length()-1)
print("anchor rank upper bound and torsion order bound",descent(*anchor),tb(*anchor),flush=True)

N=54
def mask(I): return sum(1<<j for j in I)
rules=set()
def forbid(I):
    m=mask(I)
    for j in range(N-max(I)): rules.add(m<<j)
for b in range(1,N):
    for c in range(b+1,N-b):
        k=gcd(b,c); s,t=(b//k)**2,(c//k)**2
        if tb(s,t) in (8,16) and descent(s,t)==0:
            # u=bc/k²+(b+c)bc*q/(k²*a) is in the coset P0+2E.
            # P0 has order 4; 2E has exponent <=4 at rank zero and |T| dividing 16.
            # Rational order-4 points halve (0,0), hence have u=+-bc/k².
            forbid((0,b,c,b+c))
extra=0
for a,b,c in combinations(range(1,N),3):
    if (a-c)%2 or (b-c)%2: continue
    g=gcd(a,gcd(b,c)); A,B,C=a//g,b//g,c//g
    s,t=C*C-B*B,C*C-A*A
    T=tb(s,t)
    if T not in (4,8,12,16) or descent(s,t): continue
    # A hit sextuple gives x>0 with x, x+s, x+t, x+C² all squares.
    # Its elliptic point belongs to 2E, of order dividing T/4.
    candidates=[]
    if T==16 and isqrt(s*t)**2==s*t:
        candidates=[isqrt(s*t)]
    if T==12:
        # Positive 3-division root is unique, and must be integral:
        # rational-root denominator divides 3 and is a square.
        f=lambda x:3*x**4+4*(s+t)*x**3+6*s*t*x*x-(s*t)**2
        lo,hi=0,s*t+1
        while hi-lo>1:
            mid=(hi+lo)//2
            if f(mid)<0: lo=mid
            else: hi=mid
        if f(hi)==0: candidates=[hi]
    if any(all(isqrt(n)**2==n for n in (x,x+s,x+t,x+C*C)) for x in candidates):
        continue
    if T!=4: extra+=1
    forbid(tuple((c+e)//2 for e in (-c,-b,-a,a,b,c)))
bounds=[(7,4),(12,5),(15,6),(22,7),(26,8),(35,9),(40,10),(51,11),(52,12)]
print("forbidden translated quartet/sextuple counts",*[sum(m.bit_count()==k for m in rules) for k in (4,6)],
      "additional sextuple shapes beyond torsion bound four",extra,flush=True)

# Exact increasing-index DFS. When the penultimate variable of a forbidden
# pattern is selected, remove its last variable from all descendants.
src=r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cstdint>
using U=uint64_t;
struct R{U req,ban;}; struct W{U m;int v;};
std::vector<R> rule[54]; std::vector<W> win[54];
FILE* out; long long nodes=0,count=0;
int pop(U n){return __builtin_popcountll(n);}
int hi(U n){return 63-__builtin_clzll(n);}
void walk(U x,U left,int need){
 ++nodes;
 if(need==0){++count;fprintf(out,"%llu\n",(unsigned long long)x);return;}
 while(pop(left)>=need){
  U b=left&-left;left-=b;int i=hi(b);U next=left,z=x|b;
  for(auto r:rule[i]) if((z&r.req)==r.req) next&=~r.ban;
  if(pop(next)<need-1)continue;
  bool ok=true;
  for(auto w:win[i]){
   int h=pop(z&w.m);
   if(h>w.v || pop(next&~w.m)+w.v-h<need-1){ok=false;break;}
   if(h==w.v)next&=~w.m;
  }
  if(ok && pop(next)>=need-1)walk(z,next,need-1);
 }
}
int main(int argc,char**argv){
 int N=atoi(argv[1]),target=atoi(argv[2]);
 U fixed=strtoull(argv[3],0,10),dom=strtoull(argv[4],0,10);
 out=fopen(argv[5],"w");int nr;scanf("%d",&nr);
 for(int j=0;j<nr;j++){
  unsigned long long m;scanf("%llu",&m);
  if(m&~(fixed|dom))continue;
  U v=m&~fixed;
  if(!v){fclose(out);return 0;}
  U b=1ULL<<hi(v);v-=b;
  if(!v){dom&=~b;continue;}
  rule[hi(v)].push_back({v,b});
 }
 for(int i=0;i<N;i++){
  auto &a=rule[i];
  std::sort(a.begin(),a.end(),[](R x,R y){return x.req<y.req;});
  std::vector<R> c;
  for(auto r:a){if(!c.empty()&&c.back().req==r.req)c.back().ban|=r.ban;else c.push_back(r);}
  a.swap(c);
 }
 int nb;scanf("%d",&nb);
 for(int k=0;k<nb;k++){int l,v;scanf("%d%d",&l,&v);
  for(int s=0;s+l<=N;s++){U m=((1ULL<<l)-1)<<s;int h=pop(m&fixed);
   if(h>v){fclose(out);return 0;}
   if(h==v)dom&=~m;
   else for(int i=0;i<N;i++)if(m&(1ULL<<i))win[i].push_back({m,v});
  }
 }
 walk(fixed,dom,target-pop(fixed));fclose(out);
 printf("nodes=%lld survivors=%lld",nodes,count);
}
'''
inp=str(len(rules))+"\n"+"\n".join(map(str,sorted(rules)))+"\n"+str(len(bounds))+"\n"+"".join(f"{n} {v}\n" for n,v in bounds)
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp); (w/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
    for name,n,k,fixed,absent in [
        ("12-hit prefix and lone tail hit 52",54,13,(0,51,52),(53,)),
        ("12-hit prefix and lone tail hit 53",54,13,(0,51,53),(52,)),
        ("four anchors",54,13,(0,1,52,53),()),
        ("52-window equality sieve",52,12,(0,51),())
    ]:
        f=mask(fixed); dom=((1<<n)-1)^f^mask(absent)
        p=subprocess.run([str(w/"s"),str(n),str(k),str(f),str(dom),str(w/"out")],
                         input=inp,capture_output=True,text=True,check=True)
        M=list(map(int,(w/"out").read_text().split()))
        print(name,p.stdout,"first masks",[tuple(i for i in range(n) if m>>i&1) for m in M[:2]],flush=True)
        if len(M)<=100: print("all masks (hex)",*[hex(m)[2:] for m in M],flush=True)
```

