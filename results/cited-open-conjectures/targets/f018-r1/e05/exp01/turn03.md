```python
from itertools import combinations
from functools import lru_cache, reduce
from collections import defaultdict, Counter
from math import comb, gcd
from fractions import Fraction

def edge(u,v): return tuple(sorted((u%9,v%9)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wing=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wing))
def canonical(s):
    return min(tuple(sorted(edge(a+3*k,b+3*k) for a,b in s)) for k in range(3))
supports=[s for s in combinations(D,6)
          if all(not cross(e,f) for e,f in combinations(s,2))
          and {walk[e][0] for e in s if e in walk}=={0,1,2} and canonical(s)==s]
def kind(s,i):
    L={l for e in s if e in walk for g,l,r in [walk[e]] if g==i}
    R={r for e in s if e in walk for g,l,r in [walk[e]] if (g+1)%3==i}
    if (L,R)==({1},{1}): return "F"
    if (L,R)==({0},{0}): return "N"
    return "R" if L=={0} else "L"

B=64; U=[B**i for i in range(6)]
def unpack(k): return tuple(k//u%B for u in U)
@lru_cache(None)
def endpoint_table(e,m):
    # First three fields: x loads. Last three: numbers of optional marks,
    # before any marks are placed. Sum over labeled length-count tables.
    if e in wing: return {m*U[3+wing.index(e)]:1}
    i,l,r=walk[e]; j=(i+1)%3
    T=defaultdict(int)
    for z in range(m+1):
        for t in range(m-z+1):
            h=(m-z)*U[j]+t*U[i]
            o=l*(m-t)*U[3+i]+r*z*U[3+j]
            T[h+o]+=comb(m,z)*comb(m-z,t)
    return dict(T)
def product(s,p):
    assert sum(p)<B
    d={0:1}
    for v in sorted((endpoint_table(e,m) for e,m in zip(s,p)),key=len):
        b=defaultdict(int)
        for t,n in v.items():
            for u,c in d.items(): b[t+u]+=n*c
        d=b
    return d

def trim(f):
    while f and not f[-1]: f.pop()
    return f
def primitive(f):
    g=reduce(gcd,f,0)
    return [v//g for v in f] if g>1 else f
@lru_cache(None)
def realroot(f):
    # Coefficients in ascending order, no zero leading/trailing terms.
    n=len(f)-1
    if n<=1: return True
    if n==2: return f[1]**2>=4*f[0]*f[2]
    A=list(f); C=primitive([i*f[i] for i in range(1,len(f))])
    plus=[1,1]; minus=[(-1)**n,(-1)**(n-1)]
    while C:
        R=A[:]
        while len(R)>=len(C):
            u,v=R[-1],C[-1]; h=len(R)-len(C)
            R=[abs(v)*q for q in R]
            for i,c in enumerate(C): R[h+i]-=u*(1 if v>0 else -1)*c
            R=primitive(trim(R))
        if not R: break
        R=[-q for q in R]
        sign=1 if R[-1]>0 else -1
        plus.append(sign); minus.append(sign*(-1)**(len(R)-1))
        A,C=C,R
    def changes(v): return sum(a!=b for a,b in zip(v,v[1:]))
    return changes(minus)-changes(plus)==n-(len(C)-1)

def investigate(s,p,overall,examples):
    K=''.join(kind(s,i) for i in range(3))
    P=product(s,p)
    den=tuple(sum(m for e,m in zip(s,p) if cross(e,f)) for f in seed)
    starts=[sum(m for e,m in zip(s,p) if e in walk and walk[e][0]==i) for i in range(3)]
    H=defaultdict(list)
    for u,c in P.items():
        loads=unpack(u)[:3]; opp=unpack(u)[3:]
        H[loads].append((opp,c))
    for j in range(3):
        if K[j] in "FN": continue
        label="fixed L elsewhere" if any(K[i]=="L" for i in range(3) if i!=j) else "no fixed L elsewhere"
        b,c=(j+1)%3,(j+2)%3
        for h,tab in H.items():
            E=tuple(starts[i]+h[(i+2)%3]-h[(i+1)%3] for i in range(3))
            weights=defaultdict(lambda:defaultdict(int))
            for o,v in tab:
                for k in range(o[b]+1):
                    w=v*comb(o[b],k)
                    for n in range(o[c]+1):
                        weights[k,n][o[j]]+=w*comb(o[c],n)
            for (k,n),w in weights.items():
                lo,hi=min(w),max(w)
                if hi<2: continue
                overall[label,"rows"]+=1
                raw=tuple(w.get(i,0) for i in range(lo,hi+1))
                f=tuple(primitive(list(raw)))
                # The actual row polynomial is a monomial shift times
                # (1+a_j)^lo * f(1+a_j), up to a positive scalar.
                rr=realroot(f)
                if not rr:
                    overall[label,"nonreal"]+=1
                A=[sum(t*comb(i,m) for i,t in w.items() if i>=m) for m in range(hi+1)]
                for m in range(1,hi):
                    L,M,R=A[m-1:m+2]
                    assert min(L,R)>0
                    overall[label,"triples"]+=1
                    central=list(E); central[b]+=k; central[c]+=n; central[j]+=m
                    ctr=tuple(t-d for t,d in zip((*central,*h),den))
                    case=(s,p,K,j,ctr,(L,M,R),lo,raw)
                    if M*M<L*R:
                        print("VIOLATION seed,support,powers,pattern,direction,center,triple,lo,histogram",seed,case,flush=True)
                        raise SystemExit
                    if not rr and label not in examples:
                        examples[label]=case
                    # Newton's stronger inequality using the true row degree.
                    if M*M*m*(hi-m)<L*R*(m+1)*(hi-m+1):
                        overall[label,"Newton failures"]+=1
                        if (label,"Newton") not in examples: examples[label,"Newton"]=case

overall=Counter(); examples={}; products=0
for s in supports:
    for p in [(2,)*6,tuple(1+(2*i+1)%4 for i in range(6)),
              tuple(5 if e in walk and walk[e][1:]==(1,1) else 1+(i%2)
                    for i,e in enumerate(s))]:
        if sum(p)<9: p=(p[0]+9-sum(p),*p[1:])
        investigate(s,p,overall,examples); products+=1
print("seed",seed,"maximal cyclic representatives",len(supports),"products",products)
print("Central rows tested via their exact opportunity histograms:",sorted(overall.items()))
print("Distinct primitive opportunity polynomials tested by exact Sturm/discriminant:",realroot.cache_info())
for k,v in examples.items(): print("obstruction (not a counterexample)",k,v)
```
