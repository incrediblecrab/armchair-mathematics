```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, hashlib, shutil, subprocess, time, zlib
from sympy import factorint, primerange

start=time.monotonic()
@lru_cache(None)
def fac(n): return tuple((int(p),int(k)) for p,k in factorint(n).items())
@lru_cache(None)
def qr(p): return {j*j%p for j in range(1,p)}
def sc(n,p):
    assert n
    v=0
    while n%p==0: v^=1; n//=p
    return v | (({1:0,3:3,5:2,7:1}[n%8] if p==2 else int(n%p not in qr(p)))<<1)
def ins(B,n):
    while n:
        k=n.bit_length()-1
        if k not in B: B[k]=n; return
        n^=B[k]
def red(B,n):
    for k in sorted(B,reverse=True):
        if n>>k&1: n^=B[k]
    return n
def constraints(basis,roots,known,genus):
    rows={}; P={2}
    for e,f in combinations(roots,2): P.update(p for p,k in fac(abs(e-f)))
    for p in sorted(P):
        w=3 if p==2 else 2
        goal=genus*(3 if p==2 else 2)
        def code(D): return sum(sc(d,p)<<(w*i) for i,d in enumerate(D[:-1]))
        B={}
        for D in known: ins(B,code(D))
        for k in range(12):
            if len(B)==goal: break
            for r in sorted(set(e%p**(k+1) for e in roots)):
                if len(B)==goal: break
                for j in range(1,9 if p==2 else p):
                    if j%p==0: continue
                    D=tuple(r+j*p**k-e for e in roots)
                    if 0 not in D and sc(prod(D),p)==0:
                        ins(B,code(D))
                        if len(B)==goal: break
        assert len(B)<=goal
        if len(B)!=goal: continue
        rr=[0]*(2*genus*w)
        for j,(d,m) in enumerate(basis):
            z=sc(d,p)
            h=red(B,sum(z<<(w*i) for i in range(2*genus) if m>>i&1))
            while h:
                b=h&-h; h-=b; rr[b.bit_length()-1]|=1<<j
        for row in rr: ins(rows,row)
    return len(rows)
def branch(E):
    return [tuple(r-e if r!=e else prod(r-f for f in E if f!=r) for e in E) for r in E]
@lru_cache(None)
def erank(s,t):
    E=(-t,-s,0)
    # Use coordinates (u,u+s) in this descent.
    E=E[::-1]
    basis=[(-1,3)]+[(p,1) for p,k in fac(s*t)]+[(p,2) for p,k in fac(s*(t-s))]
    return len(basis)-constraints(basis,E,branch(E),1)-2
@lru_cache(None)
def tors(s,t):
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
def mask(I): return sum(1<<i for i in I)
rules=set()
def forbid(I):
    m=mask(I)
    for i in range(54-max(I)): rules.add(m<<i)
for b in range(1,54):
    for c in range(b+1,54-b):
        k=gcd(b,c); s,t=(b//k)**2,(c//k)**2
        if tors(s,t) in (8,16) and erank(s,t)==0: forbid((0,b,c,b+c))
for a,b,c in combinations(range(1,54),3):
    if (a-c)%2 or (b-c)%2: continue
    g=gcd(a,gcd(b,c)); A,B,C=a//g,b//g,c//g
    s,t=C*C-B*B,C*C-A*A; T=tors(s,t)
    if T not in (4,8,12,16) or erank(s,t): continue
    candidates=[]
    if T==16 and isqrt(s*t)**2==s*t: candidates=[isqrt(s*t)]
    if T==12:
        f=lambda x:3*x**4+4*(s+t)*x**3+6*s*t*x*x-(s*t)**2
        lo,hi=0,s*t+1
        while hi-lo>1:
            mid=(hi+lo)//2
            if f(mid)<0: lo=mid
            else: hi=mid
        if not f(hi): candidates=[hi]
    if not any(all(isqrt(n)**2==n for n in (x,x+s,x+t,x+C*C)) for x in candidates):
        forbid(tuple((c+e)//2 for e in (-c,-b,-a,a,b,c)))
print("regenerated elliptic exclusions",Counter(m.bit_count() for m in rules),flush=True)

src=r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using U=unsigned long long;
struct R{U req,ban;};struct W{U m;int v;};
std::vector<R> rule[54];std::vector<W> win[54];
int pop(U n){return __builtin_popcountll(n);}int hi(U n){return 63-__builtin_clzll(n);}
void walk(U x,U left,int need){
 if(!need){printf("%llu\n",x);return;}
 while(pop(left)>=need){
  U b=left&-left;left-=b;int i=hi(b);U next=left,z=x|b;
  for(auto r:rule[i])if((z&r.req)==r.req)next&=~r.ban;
  if(pop(next)<need-1)continue;
  bool ok=true;
  for(auto w:win[i]){int h=pop(z&w.m);
   if(h>w.v||pop(next&~w.m)+w.v-h<need-1){ok=false;break;}
   if(h==w.v)next&=~w.m;
  }
  if(ok&&pop(next)>=need-1)walk(z,next,need-1);
 }
}
int main(int argc,char**argv){
 U fixed=strtoull(argv[1],0,10),dom=strtoull(argv[2],0,10);
 int nr;if(scanf("%d",&nr)!=1)return 1;
 for(int j=0;j<nr;j++){U m;if(scanf("%llu",&m)!=1)return 1;
  if(m&~(fixed|dom))continue;U v=m&~fixed;if(!v)return 0;
  U b=1ULL<<hi(v);v-=b;if(!v){dom&=~b;continue;}rule[hi(v)].push_back({v,b});
 }
 for(auto &a:rule){
  std::sort(a.begin(),a.end(),[](R x,R y){return x.req<y.req;});std::vector<R> c;
  for(auto r:a){if(!c.empty()&&c.back().req==r.req)c.back().ban|=r.ban;else c.push_back(r);}a.swap(c);
 }
 int lens[]={7,12,15,22,26,35,40,51,52},vs[]={4,5,6,7,8,9,10,11,12};
 for(int k=0;k<9;k++)for(int s=0;s+lens[k]<=54;s++){
  U m=((1ULL<<lens[k])-1)<<s;int h=pop(m&fixed);
  if(h>vs[k])return 0;if(h==vs[k])dom&=~m;
  else for(int i=0;i<54;i++)if(m&(1ULL<<i))win[i].push_back({m,vs[k]});
 }
 walk(fixed,dom,13-pop(fixed));
}
'''
# Initial anchor-pair certificates are exactly the bit words from turn 6.
words="""244120100a08 2280030910800 406411e201820 182c01000 800210000 254027204400 c520402284600 2004d6400400 4008800061000 a400040400000 22102252c0000 428444200000 90080000000 a400100300000 140460000 230000000 880062000000 310284900000 21402000000 b006020800000 1108412000000 152804000000 c42191a000000 61010a8000000 2000030000000 2530440000000 3700aa0000000 420000000000 5000500000000 1142000000000 2e34000000000 c004400000000 220000000000 a2000000000 82000000000 4800000000000 0 600000000000 0 3080000000000 e000000000000 700000000000 8200000000000 0 0 0 2000000000000 0 8000000000000"""
pairs={(b,c) for b,h in enumerate(words.split(),2) for c in range(b+1,52) if int(h,16)>>c&1}
assert len(pairs)==234
rules.update(mask((0,1,b,c,52,53)) for b,c in pairs)
def reflect(m): return int(f"{m:054b}"[::-1],2)
with TemporaryDirectory() as td:
    w=Path(td); (w/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
    txt=str(len(rules))+"\n"+"\n".join(map(str,sorted(rules)))+"\n"
    groups=[]
    for fixed,absent in [((0,51,52),(53,)),((0,51,53),(52,)),((0,1,52,53),())]:
        f=mask(fixed); dom=((1<<54)-1)^f^mask(absent)
        z=subprocess.run([str(w/"s"),str(f),str(dom)],input=txt,text=True,capture_output=True,check=True)
        G=list(map(int,z.stdout.split()))
        groups.append({min(m,reflect(m)) for m in G})
        print("fixed,absent,oriented and reflection-canonical counts",fixed,absent,len(G),len(groups[-1]),flush=True)
M=sorted(set.union(*groups))
contain=[sum(1<<j for j,m in enumerate(M) if m>>i&1) for i in range(54)]
allbits=(1<<len(M))-1
def support(I):
    h=allbits
    for i in I: h&=contain[i]
    return h
def shape(I):
    g=gcd(*(i-I[0] for i in I[1:]))
    S=tuple((i-I[0])//g for i in I)
    return min(S,tuple(S[-1]-s for s in reversed(S)))
def embeddings(S):
    for A in sorted({S,tuple(S[-1]-i for i in reversed(S))}):
        for k in range(1,53//A[-1]+1):
            for j in range(54-k*A[-1]):
                yield tuple(j+k*i for i in A)
def model(S):
    L=lcm(*S[1:]); C=L*prod(p for p,k in fac(prod(S[1:])//L) if k%2)
    E=tuple(-C//s for s in S[1:])
    V=isqrt(prod(-e for e in E)); assert V*V==prod(-e for e in E)
    return C,E,V
def grank(E):
    basis=[(-1,30),(-1,24)]
    P={2}
    for e,f in combinations(E,2): P.update(p for p,k in fac(abs(e-f)))
    for p in sorted(P):
        cls=defaultdict(list)
        for i,e in enumerate(E): cls[e%p].append(i)
        for I in cls.values():
            for j in I[1:]: basis.append((p,(1<<I[0])|(1<<j)))
    return len(basis),constraints(basis,E,branch(E)+[tuple(-e for e in E)],2)

# A generic Mumford-chart collision modulo p^2 supplies the first
# two formal logarithm coordinates of a multiple of [(0,V)-infinity].
def tangent(E,V,p):
    m=p*p
    def tr(a):
        while a and not a[-1]: a.pop()
        return a
    def sub(a,b):
        return tr([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%m for i in range(max(len(a),len(b)))])
    def mul(a,b):
        if not a or not b: return []
        z=[0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b): z[i+j]+=v*w
        return tr([v%m for v in z])
    def dm(a,b):
        assert b and b[-1]==1
        a=a[:]; q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            k=len(a)-len(b); c=a[-1]; q[k]=c
            for i,h in enumerate(b): a[k+i]=(a[k+i]-c*h)%m
            tr(a)
        return tr(q),a
    def div(a,b):
        q,r=dm(a,b); assert not r
        return q
    def rem(a,b): return dm(a,b)[1]
    def inv(a,u):
        a=rem(a,u)+[0,0]
        if len(u)==2: d=a[0]; adj=[1]
        else:
            assert len(u)==3
            adj=[(a[0]-u[1]*a[1])%m,-a[1]%m]
            d=(a[0]*adj[0]+u[0]*a[1]*a[1])%m
        return mul(adj,[pow(d,-1,m)]) if d%p else None
    F=[1]
    for e in E: F=mul(F,[-e%m,1])
    v=V%m; iv=pow(2*v,-1,m); slope=F[1]*iv%m
    d2=([0,0,1],tr([v,slope]))
    def reduced(L,u,deg4):
        if deg4 and (len(L)!=4 or L[3]%p==0): return None
        h=div(sub(F,mul(L,L)),u)
        assert len(h)==3 and h[-1]%p
        h=mul(h,[pow(h[-1],-1,m)])
        out=(h,rem(sub([],L),h))
        assert not rem(sub(F,mul(out[1],out[1])),h)
        return out
    d3=reduced(tr([v,slope,(F[2]-slope*slope)*iv%m]),[0,0,0,1],False)
    D=[None,([0,1],[v]),d2,d3]
    def add(A,B,double):
        u,z=A; h,w=B
        if double:
            i=inv(mul([2],w),h)
            if i is None: return None
            k=rem(mul(div(sub(F,mul(z,z)),u),i),h)
        else:
            i=inv(u,h)
            if i is None: return None
            k=rem(mul(sub(w,z),i),h)
        return reduced(sub(z,sub([],mul(u,k))),mul(u,h),len(u)+len(h)==6)
    seen={}
    # A stop without a usable collision never excludes anything.
    for n in range(2,min((isqrt(p)+2)**4+7,1200)):
        if n>=len(D):
            d=None
            for j in range(1,min(n//2,18)+1):
                if D[j] is not None and D[n-j] is not None:
                    d=add(D[n-j],D[j],2*j==n)
                    if d is not None: break
            D.append(d)
        if D[n] is None: continue
        u,z=D[n]; w=inv(mul([2],z),u)
        if (u[1]**2-4*u[0])%p==0 or w is None: continue
        key=tuple(h%p for h in u+((z+[0,0])[:2]))
        if key not in seen: seen[key]=n; continue
        a=seen[key]
        du=[((u[i]-D[a][0][i])%m)//p for i in range(2)]
        H=rem(mul(sub([],du),w),u)
        return a,n,(H+[0,0])[1]%p,(rem(mul([0,1],H),u)+[0,0])[1]%p
    return None

@lru_cache(None)
def residuebits(s,p,sign):
    return sum(1<<h for h in range(p) if (s+h)%p==0 or (((s+h)%p in qr(p))==sign))
def certify(S):
    C,E,V=model(S); d,r=grank(E)
    if d-r-4>1: return None
    for p in (7,11,13,17,19,23,29,31,37,41,43):
        roots={-s%p for s in S}
        if len(roots)!=6: continue
        masks=[(1<<p)-1]*2
        for s in S:
            for t in (0,1): masks[t]&=residuebits(s,p,t)
        H=masks[0]|masks[1]
        if H&~mask(roots): continue
        D=tangent(E,V,p)
        if D is None: continue
        a,n,l0,l1=D
        if not l1: continue
        if any((l0 if not h else l1-l0*C*pow(h,-1,p))%p==0 for h in roots if H>>h&1): continue
        return (d,r,p,a,n,l0,l1)
    return None

alive=allbits; stalled=0; rejected=set(); proofs=[]; iterations=0
while alive&~stalled and time.monotonic()-start<244:
    selectable=alive&~stalled
    j=(selectable&-selectable).bit_length()-1
    I=tuple(i for i in range(54) if M[j]>>i&1)
    tests={}
    for A in combinations(I,6):
        S=shape(A)
        if S not in rejected:
            tests[S]=max(tests.get(S,0),(alive&support(A)).bit_count())
    for S in sorted(tests,key=lambda S:(-tests[S],S[-1],S)):
        cert=certify(S)
        if cert:
            covered=0
            for B in embeddings(S): covered|=support(B)
            assert covered>>j&1
            alive&=~covered
            proofs.append((S,cert))
            break
        rejected.add(S)
        if time.monotonic()-start>=244: break
    else: stalled|=1<<j
    iterations+=1
    if iterations%100==0: print("cover progress",iterations,alive.bit_count(),len(rejected),flush=True)
remaining={M[j] for j in range(len(M)) if alive>>j&1}
print("remaining counts by original canonical group:",[len(remaining&G) for G in groups],
      "union",len(remaining),"fully tested without exclusion",(stalled&alive).bit_count())
print("successful new shape certificates",len(proofs),"failed shape attempts",len(rejected))
print("first remaining masks",[[i for i in range(54) if m>>i&1] for m in sorted(remaining)[:8]])
# Portable full certificate ledger, not merely a hash: each row lists
# five nonzero primitive shape indices, dimension, row rank, p,a,n,l0,l1.
ledger="".join(",".join(map(str,S[1:]+cert))+"\n" for S,cert in proofs).encode()
print("ledger SHA256",hashlib.sha256(ledger).hexdigest(),
      "base85(zlib(ASCII rows))",base64.b85encode(zlib.compress(ledger,9)).decode())
if len(remaining)<=1000:
    raw=b"".join(m.to_bytes(7,"little") for m in sorted(remaining))
    print("remaining sorted 7-byte little-endian masks, base85(zlib(data))",
          base64.b85encode(zlib.compress(raw,9)).decode())
print("seconds",round(time.monotonic()-start,2))
```
