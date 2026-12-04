```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, prod
import os, pickle

S=(0,1,11,13,20,29,30,37,45,48,51,52,56)
H=(0,1,2,5,7,12,15,22,26,35,40,51)
old=(0,1,11,13,30,45)
special=(0,3,8,35)
def norm(T): return tuple(x-T[0] for x in T)
def rev(T): return tuple(T[-1]-x for x in T[::-1])
@lru_cache(None)
def canon(V):
    g=gcd(*V); U=tuple(i//g for i in V)
    return min(U,rev(U))
def shape(T): return canon(norm(T))
def shapes(T,k): return {shape(V) for V in combinations(T,k)}
def placements(T):
    return {tuple(b+k*x for x in V) for V in (T,rev(T))
            for k in range(1,56//T[-1]+1) for b in range(57-k*T[-1])}

# On the split elliptic quartic model D=(0,L) maps to the original
# infinity. If its reduction is not killed by 24, Mazur's torsion
# classification with full rational 2-torsion proves positive rank.
def definitely_positive(T):
    L=prod(T[1:]); E=[-L//i for i in T[1:]]
    a=-sum(E); b=sum(x*y for x,y in combinations(E,2))
    for p in (59,61,67,71,73,79):
        def add(P,Q):
            if P is None: return Q
            if Q is None: return P
            x,y=P; z,w=Q
            if x==z and (y+w)%p==0: return None
            s=((3*x*x+2*a*x+b)*pow(2*y,-1,p) if x==z
               else (w-y)*pow(z-x,-1,p))%p
            t=(s*s-a-x-z)%p
            return t,(s*(x-t)-y)%p
        D=(0,L%p); R=add(D,add(D,D))
        for _ in range(3): R=add(R,R)
        if R is not None: return True
    return False

@lru_cache(None)
def factors(n):
    n=abs(n); out=[]; d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: out.append(n)
    return tuple(out)
def ins(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B: B[k]=v; return True
        v^=B[k]
    return False

# Elliptic split 2-descent; all equations imposed come from actual
# local Kummer images, so the resulting rank upper bound is conservative.
def e_bound(T):
    L=prod(T[1:]); E=tuple(-L//i for i in T[1:])
    G=(-1,)+tuple(sorted({2}|{p for i,j in combinations(T,2) for p in factors(j-i)}))
    m=len(G); eq={}
    known=[[-e for e in E]]
    for e in E:
        v=[e-f for f in E]; v[E.index(e)]=prod(n for n in v if n); known.append(v)
    for p in G:
        bits=1 if p==-1 else 3 if p==2 else 2
        target=1 if p==-1 else 3 if p==2 else 2
        sq={i*i%p for i in range(1,p)} if p>2 else set()
        @lru_cache(None)
        def sc(n):
            assert n
            if p==-1: return int(n<0)
            k=0
            while n%p==0: n//=p; k+=1
            if p==2: return ((k&1)<<2)|((((n*n-1)//8)&1)<<1)|(((n-1)//2)&1)
            return ((k&1)<<1)|int(n%p not in sq)
        def hil(a,b):
            if p==-1: return a&b
            if p==2: return ((a&b)^((a>>2)&(b>>1))^((b>>2)&(a>>1)))&1
            return (((a>>1)*(b>>1)*((p-1)//2))^((a>>1)*b)^((b>>1)*a))&1
        tab=[sum(hil(sc(g),z)<<j for j,g in enumerate(G)) for z in range(1<<bits)]
        loc={}
        def add(vals):
            c=[sc(x) for x in vals]
            if c[0]^c[1]^c[2]: return
            if ins(loc,sum(x<<(bits*j) for j,x in enumerate(c))):
                ins(eq,(tab[c[0]]^tab[c[2]]) | ((tab[c[1]]^tab[c[2]])<<m))
        for v in known: add(v)
        if p>0 and len(loc)<target:
            F=[(4 if p==2 else 1)*e for e in E]
            def vp(n):
                k=0
                while n%p==0: n//=p; k+=1
                return k
            step=1
            for _ in range(max(vp(a-b) for a,b in combinations(F,2))+(8 if p==2 else 4)):
                for e in sorted(set(F)|{v%(step*(8 if p==2 else p)) for v in F}):
                    for j in range(1,9 if p==2 else p):
                        z=e+j*step
                        if z not in F: add([z-v for v in F])
                        if len(loc)==target: break
                    if len(loc)==target: break
                if len(loc)==target: break
                step*=p
        assert len(loc)<=target
        sc.cache_clear()
    return 2*m-len(eq)-2

four={canon((0,)+tail) for tail in combinations(range(1,57),3)}
uncertain={T for T in four if not definitely_positive(T)}
rankhist=Counter()
rz=set()
for T in uncertain:
    r=e_bound(T); rankhist[r]+=1
    if not r: rz.add(T)
print("four classes; with [24]D=0 at all six auxiliary primes; rank bounds of latter:",
      len(four),len(uncertain),sorted(rankhist.items()),flush=True)
cut4=set().union(*(placements(T) for T in rz|{shape(special)}))
print("certified rank-zero shapes, placements (including exceptional shape), placements without exceptional:",
      len(rz),len(cut4),len(cut4-placements(special)),flush=True)
# For an affirmative survival claim, independently certify every four
# as positive rank or inherited from S or H. Do not equate rank upper
# bound >0 with positive rank.
ok4=(four-uncertain)|shapes(S,4)|shapes(H,4)
bad4safe=set().union(*(placements(T) for T in (four-ok4)|{shape(special)}))
oldsets=[frozenset(V) for V in placements(old)]
nextbad=defaultdict(int)
for i,j,k,l in bad4safe: nextbad[i,j,k]|=1<<l
print("conservative four-cut placements:",len(bad4safe),flush=True)

if os.path.isfile("join57_cache_v1.pkl"):
    with open("join57_cache_v1.pkl","rb") as f: witness,_,_,_=pickle.load(f)
else:
    witness=set()
    for q in range(1,8001):
        cs=defaultdict(list)
        for x in range(1,q+1):
            if gcd(x,q)==1: cs[x*x%q].append(x)
        for roots in cs.values():
            k=len(roots)
            for i,x0 in enumerate(roots):
                def diff(j): return roots[j%k]+j//k*q-x0
                dx=diff(i+4); x=x0
                while dx*(2*x+dx)<=56*q:
                    offsets=[]; j=i+1
                    while True:
                        z=diff(j); n=z*(2*x+z)//q
                        if n>56: break
                        offsets.append(n); j+=1
                    witness.update(canon((0,)+V) for V in combinations(offsets,4))
                    x+=q
ok5=witness|shapes(S,5)
print("witnessed-or-inherited five classes:",len(ok5),flush=True)
@lru_cache(None)
def aff(T,p):
    sq={x*x%p for x in range(1,p)}
    return frozenset(t for t in range(p) if len({(t+i)%p in sq for i in T if (t+i)%p})<=1)
ps=(11,13,17,19,23,29,31,37,41,43,47)
anchors={(0,1,11,13,20,29),(0,1,12,15,16,20),(0,7,11,14,15,19),
         (0,11,13,14,15,19),(0,4,6,21,25,34),(0,1,7,22,23,32),
         (0,3,11,18,19,35),(0,5,8,11,19,27),(0,1,7,15,22,32),
         (0,1,7,15,23,32),(0,1,15,22,23,32),(0,4,5,11,26,36),
         (0,4,5,26,27,36)}
anchors|={rev(T) for T in anchors}
stats=Counter(); choices=[]; main=[]
@lru_cache(None)
def individually_inherited(T): return shapes(T,5)<=ok5
def handle(U):
    if any(V.issubset(U) for V in oldsets): return
    stats["passed four + old6"]+=1
    A=U[:6]; d=U[7]; B=norm(U[7:])
    if not individually_inherited(B): return
    stats["both blocks pass all previous cuts individually"]+=1
    viable=[]
    for p in ps:
        if min(len({x%p for x in V}) for V in (A,B))<6: continue
        a=aff(A,p); b={(x-d)%p for x in aff(B,p)}
        if a and b and not a&b: viable.append(p)
    if not viable: return
    stats["also joint affine incompatibility"]+=1
    v=tuple(viable)
    if A==S[:6] and ({17,23}&set(v)): main.append((U,v))
    choices.append((U,v))

def extend(U,mask):
    if len(U)==13:
        handle(U); return
    while mask.bit_count()>=13-len(U):
        z=mask&-mask; mask^=z; k=z.bit_length()-1
        m=mask
        for i,j in combinations(U,2): m&=~nextbad.get((i,j,k),0)
        extend(U+(k,),m)
for A in sorted(anchors):
    if not individually_inherited(A) or any(t in bad4safe for t in combinations(A,4)): continue
    mask=(1<<57)-(1<<(A[-1]+1))
    for v in combinations(A,3): mask&=~nextbad.get(v,0)
    extend(A,mask)
print("anchored search counts",stats,"main has previously computed disk",len(main),flush=True)
def score(row):
    U,v=row
    missing=shapes(U,5)-ok5
    return (len(missing),min((T[-1] for T in missing),default=100),U,v)
for label,rows in (("disk certified",main),("all",choices)):
    print(label,"top candidates (unverified five count, minimum unresolved span, U, primes):")
    for row in sorted(map(score,rows))[:6]: print(row)
with open("join57_refined_v1.pkl","wb") as f:
    pickle.dump((rz,ok4,ok5,choices,main),f)
```
