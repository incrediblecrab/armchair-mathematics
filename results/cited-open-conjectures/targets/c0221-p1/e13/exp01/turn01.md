```python
import marshal, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="g24-schur-"))
program = r'''
from functools import lru_cache
from itertools import product, permutations
from collections import defaultdict, Counter
from fractions import Fraction
from math import gcd, lcm, prod
import json, time

letters = {s: tuple(j for j in range(4) if s >> j & 1) for s in range(1,16)}
order = {s: (-len(t), t) for s,t in letters.items()}
def compatible(x,y):
    return all(a <= b for a,b in zip(letters[x],letters[y]))
def sign(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])

# Straightening uses only products of two flag minors on four letters.
# Two bits per exponent suffice for such a product. Lex-leading terms
# are the diagonal terms, distinct for standard pairs of fixed shape.
@lru_cache(None)
def minor(s):
    return {sum(1 << (2*(15-4*i-j)) for i,j in enumerate(t)): sign(t)
            for t in permutations(letters[s])}
@lru_cache(None)
def pairpoly(x,y):
    d = defaultdict(int)
    for k,v in minor(x).items():
        for l,w in minor(y).items():
            d[k+l] += v*w
    return {k:v for k,v in d.items() if v}
pairs = [(x,y) for x in letters for y in letters if order[x] <= order[y]]
rel = {}
for x,y in pairs:
    if compatible(x,y): continue
    choices = [(s,t) for s,t in pairs if compatible(s,t)
               and s.bit_count()==x.bit_count() and t.bit_count()==y.bit_count()
               and (s&t,s|t)==(x&y,x|y)]
    leads = {max(pairpoly(s,t)):(s,t) for s,t in choices}
    f = pairpoly(x,y).copy()
    expansion = []
    while f:
        k = max(f)
        s,t = leads[k]
        g = pairpoly(s,t)
        assert g[k] == 1 and order[s] < order[x]
        c = f[k]
        expansion.append((s,t,c))
        for i,v in g.items():
            f[i] = f.get(i,0)-c*v
            if not f[i]: del f[i]
    rel[x,y] = expansion

@lru_cache(None)
def straighten(S):
    for i,xy in enumerate(zip(S,S[1:])):
        if xy not in rel: continue
        d = defaultdict(int)
        for s,t,c in rel[xy]:
            U = tuple(sorted(S[:i]+(s,t)+S[i+2:], key=order.__getitem__))
            for V,v in straighten(U): d[V] += c*v
        return tuple((V,v) for V,v in d.items() if v)
    return ((S,1),)

def subsh(L):
    return product(*(range(low,high+1) for low,high in zip(L[1:]+(0,),L)))
def addletter(S,L,U,j):
    t = list(S)+[0]*(L[0]-U[0])
    for end,start in zip(L,U):
        for i in range(start,end): t[i] |= 1 << (j-1)
    return tuple(t)

@lru_cache(maxsize=2048)
def tabs(L,r):
    j = len(r)
    if not j: return (((),()),) if not any(L) else ()
    if any(L[j:]) or sum(L)<sum(r) or (sum(L)-sum(r))%2: return ()
    out = []
    for U in subsh(L):
        k = sum(L)-sum(U)
        if k%2 != r[-1]: continue
        for S,h in tabs(U,r[:-1]):
            out.append((addletter(S,L,U,j),h+(k,)))
    return tuple(out)

def matrix(L,r):
    src = {S:i for i,(S,h) in enumerate(tabs(L,r))}
    rows = []
    for U in subsh(L):
        k = sum(L)-sum(U)
        if not k or k%2: continue
        for S,h in tabs(U,r):
            V = addletter(S,L,U,5)
            changed = [s^16 for s in V if s&16]
            fixed = tuple(s for s in V if not s&16)
            a,c = defaultdict(int),defaultdict(int)
            for j in range(4):
                b = 1<<j
                if any(s&b for s in changed): continue
                sg = (-1)**sum((s>>(j+1)).bit_count() for s in changed)
                Z = tuple(sorted(fixed+tuple(s|b for s in changed),key=order.__getitem__))
                for T,e in straighten(Z):
                    i = src[T]
                    a[i] += sg*e
                    c[i] += h[j]*sg*e
            A,C = ({i:x for i,x in z.items() if x} for z in (a,c))
            if A or C: rows.append((A,C))
    return len(src),rows

# This is the transpose-side hit map. On a residual highest-weight
# polynomial F(X,Y), Y-degree k>0 even, its value is
# sum_j (1+q*h_j) F(X,X_j). This spans precisely the hits: monomials
# in Y index all polarized operators, and restriction to highest
# weights is exact in characteristic zero.
def modpiv(rows,n,q=0,p=1009):
    E,ids,cols,det = {},[],[],1
    for i in sorted(range(len(rows)),key=lambda i:len(rows[i][0])+(q!=0)*len(rows[i][1])):
        a,c = rows[i]
        w = dict(a)
        if q:
            for j,v in c.items(): w[j] = w.get(j,0)+q*v
        w = {j:v%p for j,v in w.items() if v%p}
        while w:
            j = min(w)
            t = w[j]
            if j not in E:
                ids.append(i); cols.append(j); det = det*t%p
                s = pow(t,-1,p)
                E[j] = {k:v*s%p for k,v in w.items()}
                break
            for k,v in E[j].items():
                b = (w.get(k,0)-t*v)%p
                if b: w[k] = b
                else: w.pop(k,None)
        if len(ids)==n: break
    return ids,cols,det

def primitive(w):
    if not w: return w
    g = 0
    for v in w.values():
        g = gcd(g,v)
        if g==1: break
    if w[min(w)]<0: g = -g
    return w if g==1 else {i:v//g for i,v in w.items()}
def eliminate(w,u,j):
    a,b = w[j],u[j]
    g = gcd(a,b)
    a,b = a//g,b//g
    if b!=1: w = {i:x*b for i,x in w.items()}
    for i,x in u.items():
        z = w.get(i,0)-a*x
        if z: w[i] = z
        else: w.pop(i,None)
    return primitive(w)
def insert(w,E):
    w = primitive(w)
    while w:
        j = min(w)
        if j not in E:
            E[j] = w
            return w
        w = eliminate(w,E[j],j)
    return {}
def dot(a,b):
    if len(a)>len(b): a,b = b,a
    return sum(v*b.get(i,0) for i,v in a.items())

def check(L,r):
    straighten.cache_clear()
    n,rows = matrix(L,r)
    ids,cols,det = modpiv(rows,n)
    R = len(ids)
    ans = dict(n=n,rows=len(rows),R=R,pivot=det)
    if R==n:
        return dict(ans,closure=0)
    E = {}
    for i in ids:
        a,c = rows[i]
        z = insert(dict(a,**{}) | {n+j:v for j,v in c.items()},E)
        assert z and min(z)<n
    eq = [(p,{i:v for i,v in E[p].items() if i<n},
              {i-n:v for i,v in E[p].items() if i>=n}) for p in sorted(E,reverse=True)]
    def solve(v,free=None):
        t = {} if free is None else {free:1}
        for p,a,c in eq:
            s = -dot(a,t)-dot(c,v)
            if s: t[p] = s//a[p] if s%a[p]==0 else Fraction(s,a[p])
        den = lcm(*(x.denominator for x in t.values()))
        return {i:int(x*den) for i,x in t.items()},den
    span,queue = {},[]
    for i in range(n):
        if i in E: continue
        v,den = solve({},i)
        if any(dot(a,v) for a,c in rows):
            return dict(ans,status="classical modular pivot insufficient")
        w = insert(v,span)
        assert w
        queue.append(w)
    for v in queue:
        t,den = solve(v)
        if any(dot(a,t)+den*dot(c,v) for a,c in rows):
            for p in (1009,10007):
                for q in (1,2,7):
                    I,P,d = modpiv(rows,n,q,p)
                    if len(I)>R:
                        J = I[:R+1]
                        ii,pp,dd = modpiv([rows[j] for j in J],n,q,p)
                        assert len(pp)==R+1
                        return dict(ans,status="COUNTEREXAMPLE",q=q,p=p,
                                    I=[J[j] for j in ii],P=pp,minor=dd)
            return dict(ans,status="exact lift obstruction; minor not isolated")
        w = insert(t,span)
        if w: queue.append(w)
    return dict(ans,closure=len(span))

def shapes(d):
    return [(x,y,z,d-x-y-z) for x in range(d,-1,-1)
            for y in range(min(x,d-x),-1,-1)
            for z in range(min(y,d-x-y),-1,-1) if 0<=d-x-y-z<=z]
def jobs():
    aorder = (2,1,3,0,4)
    alljobs = [(a,B,L) for a in aorder for B in range(7) for L in shapes(a+2*B)]
    return sorted(alljobs,key=lambda t:(not (0<t[0]<4 and t[2][0]>=6),
                     t[1],aorder.index(t[0]),-t[2][0],t[2]))

def run(work,budget=180):
    out = work/"results.jsonl"
    past = [json.loads(s) for s in out.read_text().splitlines()] if out.exists() else []
    done = {(z["a"],z["B"],tuple(z["L"])) for z in past}
    start = time.monotonic()
    group = None
    for a,B,L in jobs():
        if (a,B,L) in done: continue
        if time.monotonic()-start>budget: break
        if group!=(a,B):
            print("starting a,B =",a,B,"after",len(past),"blocks",flush=True)
            group = (a,B)
        z = dict(a=a,B=B,L=L,**check(L,(0,)*(4-a)+(1,)*a))
        with out.open("a") as f: f.write(json.dumps(z)+"\n")
        past.append(z)
        if "status" in z:
            print(z,flush=True)
            break
    print("finished",len(past),"/",len(jobs()),"blocks; nonzero classical kernels",
          sum(z["n"]>z["R"] for z in past),flush=True)
    for z in [z for z in past if z["n"]>z["R"] and z["L"][0]>=6][:15]:
        print(z)
'''
code = compile(program, "<g24-schur>", "exec")
(work/"engine.marshal").write_bytes(marshal.dumps(code))
print("Reusable computation directory:", work, flush=True)
exec(code)
run(work)
```
