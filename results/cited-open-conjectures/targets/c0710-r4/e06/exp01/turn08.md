```python
# Recover the 52-window equality classes independently of the unavailable
# reference. A finite sextuple certificate is not an impossibility rule:
# reconstruct and score every progression it permits, in both orientations.
from collections import defaultdict, Counter
from functools import lru_cache as cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, time, base64, zlib, hashlib
from sympy import factorint, primerange

start=time.monotonic()
@cache(None)
def fac(n): return tuple((int(p),int(k)) for p,k in factorint(n).items())
@cache(None)
def qr(p): return {i*i%p for i in range(1,p)}
def sc(n,p):
    assert n
    v=0
    while n%p==0: n//=p; v^=1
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
def descent(E):
    g=(len(E)-1)//2; P={2}
    for e,f in combinations(E,2): P.update(p for p,k in fac(abs(e-f)))
    basis=[(-1,30),(-1,24)] if g==2 else [(-1,3)]
    for p in sorted(P):
        cls=defaultdict(list)
        for i,e in enumerate(E): cls[e%p].append(i)
        for I in cls.values():
            for j in I[1:]: basis.append((p,(1<<I[0])|(1<<j)))
    known=[tuple(e-f if e!=f else prod(e-h for h in E if e!=h) for f in E) for e in E]
    if g==2: known.append(tuple(-e for e in E))
    rows={}
    for p in sorted(P):
        w=3 if p==2 else 2; goal=g*w
        def code(D): return sum(sc(d,p)<<(w*i) for i,d in enumerate(D[:-1]))
        B={}
        for D in known: ins(B,code(D))
        for k in range(12):
            if len(B)==goal: break
            for r in sorted(set(e%p**(k+1) for e in E)):
                if len(B)==goal: break
                for j in range(1,9 if p==2 else p):
                    if j%p==0: continue
                    D=tuple(r+j*p**k-e for e in E)
                    if 0 not in D and sc(prod(D),p)==0:
                        ins(B,code(D))
                        if len(B)==goal: break
        assert len(B)<=goal
        if len(B)!=goal: continue
        rr=[0]*(2*g*w)
        for j,(d,m) in enumerate(basis):
            z=sc(d,p)
            n=red(B,sum(z<<(w*i) for i in range(2*g) if m>>i&1))
            while n:
                b=n&-n; n-=b; rr[b.bit_length()-1]|=1<<j
        for row in rr: ins(rows,row)
    return len(basis),len(rows)
@cache(None)
def erank(s,t):
    d,r=descent((0,-s,-t)); return d-r-2
@cache(None)
def tors(s,t):
    g=0
    for p in map(int,primerange(5,100)):
        if s*t*(t-s)%p==0: continue
        n=p+1+sum(0 if not (z:=u*(u+s)*(u+t)%p) else 1 if z in qr(p) else -1 for u in range(p))
        g=gcd(g,n)
        if g==4: break
    return g
def mask(I): return sum(1<<i for i in I)
N=52; rules=set()
def forbid(I):
    m=mask(I)
    for j in range(N-max(I)): rules.add(m<<j)
for b in range(1,N):
    for c in range(b+1,N-b):
        k=gcd(b,c); s,t=(b//k)**2,(c//k)**2
        if tors(s,t) in (8,16) and erank(s,t)==0: forbid((0,b,c,b+c))
for a,b,c in combinations(range(1,N),3):
    if (a-c)%2 or (b-c)%2: continue
    g=gcd(a,gcd(b,c)); A,B,C=a//g,b//g,c//g
    s,t=C*C-B*B,C*C-A*A; T=tors(s,t)
    if T not in (4,8,12,16) or erank(s,t): continue
    X=[]
    if T==16 and isqrt(s*t)**2==s*t: X=[isqrt(s*t)]
    if T==12:
        f=lambda x:3*x**4+4*(s+t)*x**3+6*s*t*x*x-(s*t)**2
        lo,hi=0,s*t+1
        while hi-lo>1:
            mid=(hi+lo)//2
            if f(mid)<0: lo=mid
            else: hi=mid
        if f(hi)==0: X=[hi]
    if not any(all(isqrt(n)**2==n for n in (x,x+s,x+t,x+C*C)) for x in X):
        forbid(tuple((c+e)//2 for e in (-c,-b,-a,a,b,c)))

src=r'''
#include <cstdio>
#include <vector>
#include <algorithm>
using U=unsigned long long; struct R{U req,ban;}; struct W{U m;int v;};
std::vector<R> rule[52];std::vector<W> win[52];
int pop(U n){return __builtin_popcountll(n);}int hi(U n){return 63-__builtin_clzll(n);}
void walk(U x,U left,int need){
 if(!need){printf("%llu\n",x);return;}
 while(pop(left)>=need){
  U b=left&-left;left-=b;U z=x|b,next=left;int i=hi(b);
  for(auto r:rule[i])if((z&r.req)==r.req)next&=~r.ban;
  if(pop(next)<need-1)continue;bool ok=true;
  for(auto w:win[i]){int h=pop(z&w.m);
   if(h>w.v||pop(next&~w.m)+w.v-h<need-1){ok=false;break;}if(h==w.v)next&=~w.m;
  }
  if(ok&&pop(next)>=need-1)walk(z,next,need-1);
 }
}
int main(){
 U fixed=1ULL|(1ULL<<51),dom=((1ULL<<52)-1)^fixed,m;
 while(scanf("%llu",&m)==1){if(m&~(fixed|dom))continue;U v=m&~fixed;if(!v)return 0;
  U b=1ULL<<hi(v);v-=b;if(!v){dom&=~b;continue;}rule[hi(v)].push_back({v,b});
 }
 for(auto &a:rule){
  std::sort(a.begin(),a.end(),[](R x,R y){return x.req<y.req;});std::vector<R> c;
  for(auto r:a){if(!c.empty()&&c.back().req==r.req)c.back().ban|=r.ban;else c.push_back(r);}a.swap(c);
 }
 int l[]={7,12,15,22,26,35,40,51},v[]={4,5,6,7,8,9,10,11};
 for(int k=0;k<8;k++)for(int s=0;s+l[k]<=52;s++){
  U m=((1ULL<<l[k])-1)<<s;int h=pop(m&fixed);if(h>v[k])return 0;
  if(h==v[k])dom&=~m;else for(int i=0;i<52;i++)if(m&(1ULL<<i))win[i].push_back({m,v[k]});
 }
 walk(fixed,dom,10);
}
'''
def refl(m): return int(f"{m:052b}"[::-1],2)
with TemporaryDirectory() as td:
    w=Path(td); (w/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
    rr=subprocess.run([str(w/"s")],input="".join(f"{r}\n" for r in sorted(rules)),text=True,capture_output=True,check=True)
    orig=list(map(int,rr.stdout.split()))
    M=sorted({min(m,refl(m)) for m in orig})
print("52-window oriented/canonical candidate masks",len(orig),len(M),flush=True)

def tangent(E,V,p):
    m=p*p
    def tr(a):
        while a and not a[-1]: a.pop()
        return a
    def sub(a,b):
        return tr([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%m for i in range(max(len(a),len(b)))])
    def mul(a,b):
        if not a or not b: return []
        c=[0]*(len(a)+len(b)-1)
        for i,h in enumerate(a):
            for j,k in enumerate(b): c[i+j]+=h*k
        return tr([h%m for h in c])
    def dm(a,b):
        assert b and b[-1]==1
        a=a[:]; q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            k=len(a)-len(b); q[k]=a[-1]
            for i,h in enumerate(b): a[k+i]=(a[k+i]-q[k]*h)%m
            tr(a)
        return tr(q),a
    def div(a,b):
        q,r=dm(a,b); assert not r; return q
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
    def reduceD(L,u,deg4):
        if deg4 and (len(L)!=4 or L[3]%p==0): return None
        h=div(sub(F,mul(L,L)),u); assert len(h)==3 and h[-1]%p
        h=mul(h,[pow(h[-1],-1,m)])
        return h,rem(sub([],L),h)
    D=[None,([0,1],[v]),([0,0,1],tr([v,slope])),
       reduceD(tr([v,slope,(F[2]-slope*slope)*iv%m]),[0,0,0,1],False)]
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
        return reduceD(sub(z,sub([],mul(u,k))),mul(u,h),len(u)+len(h)==6)
    seen={}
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
        if (u[1]*u[1]-4*u[0])%p==0 or w is None: continue
        key=tuple(h%p for h in u+((z+[0,0])[:2]))
        if key not in seen: seen[key]=n; continue
        a=seen[key]; du=[((u[i]-D[a][0][i])%m)//p for i in range(2)]
        H=rem(mul(sub([],du),w),u)
        return a,n,(H+[0,0])[1]%p,(rem(mul([0,1],H),u)+[0,0])[1]%p
    return None

@cache(None)
def seeds(b):
    # This height limit finds points, never eliminates them.
    out={}
    for i in range(1,65):
        for j in range(1,65):
            if i==j or gcd(i,j)!=1: continue
            x=Fraction(b*i*i,j*j-i*i)
            A,B=x.numerator,x.denominator
            h=mask(k for k in range(52) if (z:=A*(A+k*B))>0 and isqrt(z)**2==z)
            if h.bit_count()>=6: out[x]=h
    return list(out.items())
@cache(None)
def res(s,p,sign):
    return sum(1<<h for h in range(p) if not (s+h)%p or (((s+h)%p in qr(p))==sign))
def cert(S):
    L=lcm(*S[1:]); C=L*prod(p for p,k in fac(prod(S[1:])//L) if k%2)
    E=tuple(-C//s for s in S[1:]); V=isqrt(prod(-e for e in E))
    assert V*V==prod(-e for e in E)
    d,r=descent(E)
    if d-r-4>1: return None
    sm=mask(S)
    candidates=[x for x,h in seeds(S[1]) if h&sm==sm]
    for p in (7,11,13,17,19,23,29,31,37,41,43,47,53,59):
        R={-s%p for s in S}
        if len(R)!=6: continue
        H=[(1<<p)-1]*2
        for s in S:
            for t in (0,1): H[t]&=res(s,p,t)
        H=H[0]|H[1]; nonbranch=H&~mask(R)
        known={}
        for x in candidates:
            if x.denominator%p:
                h=x.numerator*pow(x.denominator,-1,p)%p
                if nonbranch>>h&1: known.setdefault(h,[]).append(x)
        if mask(known)!=nonbranch: continue
        D=tangent(E,V,p)
        if D is None: continue
        a,n,l0,l1=D
        if not l1 or any((l0 if not h else l1-l0*C*pow(h,-1,p))%p==0
                         for h in range(p) if H>>h&1): continue
        assert all(len(X)==1 for X in known.values())
        return (d,r,p,a,n,l0,l1),tuple(sorted(X[0] for X in known.values()))
    return None
def shape(I):
    g=gcd(*(i-I[0] for i in I[1:]))
    S=tuple((i-I[0])//g for i in I)
    return min(S,tuple(S[-1]-s for s in reversed(S)))
def embeddings(S):
    for k in range(1,52//S[-1]+1):
        for j in range(52-k*S[-1]):
            yield tuple(j+k*s for s in S),j,k
            t=j+k*S[-1]
            yield tuple(t-k*s for s in S),t,-k
def index_masks(M):
    bs=[bytearray((len(M)+7)//8) for _ in range(52)]
    for j,m in enumerate(M):
        while m:
            b=m&-m; m-=b; bs[b.bit_length()-1][j//8]|=1<<(j%8)
    return [int.from_bytes(b,"little") for b in bs]
contain=index_masks(M)
def support(I):
    v=alive
    for i in I: v&=contain[i]
    return v
alive=(1<<len(M))-1; rejected=set(); proofs=[]; winners=set(); stalled=0
def check52(x):
    A,B=x.numerator,x.denominator
    if not A: return
    H=tuple(i for i in range(52) if (z:=A*(A+i*B))>=0 and isqrt(z)**2==z)
    if len(H)>=12:
        if A<0: x=-x-51
        winners.add(x)
def apply(S,wit):
    global alive
    D,X=wit; covered=0
    for I,j,k in embeddings(S):
        h=support(I)
        if not h: continue
        covered|=h
        for x in X: check52(k*x-j)
    assert covered
    alive&=~covered
    proofs.append((S,D,X))
steps=0
while alive&~stalled and time.monotonic()-start<246:
    # Compacting the bitset makes the late cover much cheaper.
    if len(M)>2500 and alive.bit_count()*3<len(M) and not stalled:
        M=[m for j,m in enumerate(M) if alive>>j&1]
        contain=index_masks(M); alive=(1<<len(M))-1
    avail=alive&~stalled; j=(avail&-avail).bit_length()-1
    I=tuple(i for i in range(52) if M[j]>>i&1)
    tests={}
    for A in combinations(I,6):
        S=shape(A)
        if S not in rejected:
            tests[S]=max(tests.get(S,0),support(A).bit_count())
    for S in sorted(tests,key=lambda s:(-tests[s],s[-1],s)):
        w=cert(S)
        if w is not None: apply(S,w); break
        rejected.add(S)
        if time.monotonic()-start>=246: break
    else: stalled|=1<<j
    steps+=1
    if steps%200==0: print("cover progress",steps,alive.bit_count(),len(rejected),flush=True)

print("52-window remaining / fully tested masks",alive.bit_count(),(alive&stalled).bit_count(),
      "certificates",len(proofs),"finite nonempty",sum(bool(X) for S,D,X in proofs),
      "failed shapes",len(rejected))
print("52-window equality ratios after reversing to q>0:",sorted(winners))
for x in sorted(winners):
    a=x.numerator**2; q=x.numerator*x.denominator
    for offset in range(3):
        A=a-offset*q
        print("54-term rescore (a,q,52-window offset,hit indices)",A,q,offset,
              [i for i in range(54) if (z:=A+i*q)>=0 and isqrt(z)**2==z])
ledger="".join(",".join(map(str,S[1:]+D))+";"+",".join(map(str,X))+"\n" for S,D,X in proofs).encode()
compressed=zlib.compress(ledger,9)
print("classification ledger SHA256",hashlib.sha256(ledger).hexdigest(),
      "compressed bytes",len(compressed))
if len(compressed)<=14000: print("ledger base85",base64.b85encode(compressed).decode())
if 0<alive.bit_count()<=1500:
    raw=b"".join(m.to_bytes(7,"little") for j,m in enumerate(M) if alive>>j&1)
    print("remaining sorted masks, 7-byte little endian, base85(zlib)",base64.b85encode(zlib.compress(raw,9)).decode())
print("seconds",round(time.monotonic()-start,2))
```
