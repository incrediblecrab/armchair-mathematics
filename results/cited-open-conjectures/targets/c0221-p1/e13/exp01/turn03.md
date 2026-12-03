```python
from functools import lru_cache
from itertools import product, permutations
from collections import defaultdict, Counter
from fractions import Fraction
from math import gcd, lcm, prod, comb

letters = {s: tuple(j for j in range(4) if s >> j & 1) for s in range(1,16)}
order = {s: (-len(t),t) for s,t in letters.items()}
def compatible(x,y):
    return all(a <= b for a,b in zip(letters[x],letters[y]))
def sign(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])

@lru_cache(None)
def flag(s):
    return {sum(1 << (2*(15-4*i-j)) for i,j in enumerate(t)):sign(t)
            for t in permutations(letters[s])}
@lru_cache(None)
def pair(x,y):
    d = Counter()
    for k,v in flag(x).items():
        for l,w in flag(y).items(): d[k+l] += v*w
    return {k:v for k,v in d.items() if v}
pairs = [(x,y) for x in letters for y in letters if order[x] <= order[y]]
rel = {}
for x,y in pairs:
    if compatible(x,y): continue
    choices = [(s,t) for s,t in pairs if compatible(s,t)
               and (s.bit_count(),t.bit_count()) == (x.bit_count(),y.bit_count())
               and (s&t,s|t) == (x&y,x|y)]
    leads = {max(pair(s,t)):(s,t) for s,t in choices}
    f = pair(x,y).copy()
    rel[x,y] = []
    while f:
        k = max(f)
        s,t = leads[k]
        g = pair(s,t)
        assert g[k] == 1 and order[s] < order[x]
        c = f[k]
        rel[x,y].append((s,t,c))
        for i,v in g.items():
            f[i] = f.get(i,0)-c*v
            if not f[i]: del f[i]

@lru_cache(None)
def straight(S):
    for i,st in enumerate(zip(S,S[1:])):
        if st not in rel: continue
        d = Counter()
        for s,t,c in rel[st]:
            Z = tuple(sorted(S[:i]+(s,t)+S[i+2:],key=order.__getitem__))
            for V,v in straight(Z): d[V] += c*v
        return tuple((V,v) for V,v in d.items() if v)
    return ((S,1),)
def subsh(L):
    return product(*(range(low,high+1) for low,high in zip(L[1:]+(0,),L)))
def add(S,L,U,j):
    t = list(S)+[0]*(L[0]-U[0])
    for end,start in zip(L,U):
        for i in range(start,end): t[i] |= 1 << (j-1)
    return tuple(t)
@lru_cache(2048)
def tabs(L,r):
    j = len(r)
    if not j: return (((),()),) if not any(L) else ()
    if any(L[j:]) or sum(L)<sum(r) or (sum(L)-sum(r))%2: return ()
    out = []
    for U in subsh(L):
        k = sum(L)-sum(U)
        if k%2 != r[-1]: continue
        out.extend((add(S,L,U,j),h+(k,)) for S,h in tabs(U,r[:-1]))
    return tuple(out)
def clean(w):
    return {i:v for i,v in w.items() if v}
def tableau_matrix(L,r):
    straight.cache_clear()
    src = {S:i for i,(S,h) in enumerate(tabs(L,r))}
    rows = []
    for U in subsh(L):
        k = sum(L)-sum(U)
        if not k or k%2: continue
        for S,h in tabs(U,r):
            V = add(S,L,U,5)
            changed = [s^16 for s in V if s&16]
            fixed = tuple(s for s in V if not s&16)
            a,c = Counter(),Counter()
            for j in range(4):
                b = 1<<j
                if any(s&b for s in changed): continue
                sg = (-1)**sum((s>>(j+1)).bit_count() for s in changed)
                Z = tuple(sorted(fixed+tuple(s|b for s in changed),key=order.__getitem__))
                for T,e in straight(Z):
                    i = src[T]
                    a[i] += sg*e
                    c[i] += h[j]*sg*e
            A,C = clean(a),clean(c)
            if A or C: rows.append((A,C,k))
    return len(src),rows

def modpiv(rows,n,q=0,p=1009):
    E,ids,cols,det = {},[],[],1
    for i in sorted(range(len(rows)),key=lambda i:len(rows[i][0])+(q!=0)*len(rows[i][1])):
        a,c,_ = rows[i]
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
def insert(w,E):
    w = primitive(w)
    while w:
        j = min(w)
        if j not in E:
            E[j] = w
            return w
        u = E[j]
        a,b = w[j],u[j]
        g = gcd(a,b)
        a,b = a//g,b//g
        if b!=1: w = {i:x*b for i,x in w.items()}
        for i,x in u.items():
            z = w.get(i,0)-a*x
            if z: w[i] = z
            else: w.pop(i,None)
        w = primitive(w)
    return {}
def dot(a,b):
    if len(a)>len(b): a,b = b,a
    return sum(v*b.get(i,0) for i,v in a.items())
def exact(n,rows):
    ids,cols,det = modpiv(rows,n)
    R = len(ids)
    if R==n: return R,det,0
    E = {}
    for i in ids:
        a,c,_ = rows[i]
        w = insert(dict(a) | {n+j:v for j,v in c.items()},E)
        assert w and min(w)<n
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
        assert all(not dot(a,v) for a,c,k in rows), "classical modular pivot insufficient"
        w = insert(v,span)
        assert w
        queue.append(w)
    for v in queue:
        t,den = solve(v)
        if any(dot(a,t)+den*dot(c,v) for a,c,k in rows):
            for q in (1,2,7):
                I,P,d = modpiv(rows,n,q)
                if len(I)>R:
                    J = I[:R+1]
                    ii,pp,dd = modpiv([rows[j] for j in J],n,q)
                    raise ArithmeticError(("counterexample",R,q,1009,[J[j] for j in ii],pp,dd))
            raise ArithmeticError("lift obstruction without modular witness")
        w = insert(t,span)
        if w: queue.append(w)
    return R,det,len(span)
def shapes(d):
    return [(x,y,z,d-x-y-z) for x in range(d,-1,-1)
            for y in range(min(x,d-x),-1,-1)
            for z in range(min(y,d-x-y),-1,-1) if 0<=d-x-y-z<=z]
def schurdim(L,ell):
    if any(L[ell:]): return 0
    return prod(Fraction(L[i]-L[j]+j-i,j-i) for j in range(ell) for i in range(j))
def classical_through(rows,k):
    E = {}
    for a,c,d in rows:
        if d<=k: insert(dict(a),E)
    return len(E)

data = []
gains = []
for a in (2,1,3,0,4):
    r = (0,)*(4-a)+(1,)*a
    for B in range(7):
        for L in shapes(a+2*B):
            n,rows = tableau_matrix(L,r)
            try:
                R,piv,cl = exact(n,rows)
            except ArithmeticError:
                print("block:",r,L,flush=True)
                raise
            data.append((a,B,L,n,R,piv,cl))
            if a==2 and B>=3 and n>R and L[0]>=6 and L[1] and len(gains)<5:
                r4 = classical_through(rows,4)
                r6 = classical_through(rows,6)
                if r4<r6: gains.append((L,n,r4,r6,R,piv,cl))
    zz = [z for z in data if z[0]==a]
    sums = [sum(n-R for _,b,L,n,R,p,c in zz if b==B) for B in range(7)]
    one = [sum(n-R for _,b,L,n,R,p,c in zz if b==B and not L[1]) for B in range(7)]
    assert one==[1,3,5,6,5,3,1]
    print("a, blocks, nonzero, sums of Schur multiplicities by B:",
          a,len(zz),sum(n>R for _,_,_,n,R,_,_ in zz),sums,flush=True)
assert len(data)==684
priority = [z for z in data if 0<z[0]<4 and z[2][0]>=6]
print("priority blocks, nonzero, summed nullity:",len(priority),
      sum(n>R for _,_,_,n,R,_,_ in priority),sum(n-R for _,_,_,n,R,_,_ in priority))
print("order-six gains at 0011: (L,n,rank through 4,rank through 6,full rank,pivot,closure)",gains)
print("mixed B=6 survivors (a,B,L,n,R,pivot,closure):",
      [z for z in data if 0<z[0]<4 and z[1]==6 and z[3]>z[4]])
print("whole module dimensions ell=1,2,3,4:",[int(sum(
    comb(4,a)*(n-R)*schurdim(L,ell) for a,B,L,n,R,p,c in data)) for ell in range(1,5)],flush=True)

# Independent reconstruction in ordinary multidegree, not Schur multiplicity.
@lru_cache(None)
def four(d):
    return tuple((i,j,k,d-i-j-k) for i in range(d+1)
                 for j in range(d-i+1) for k in range(d-i-j+1))
def canon(z,signs):
    z = list(z)
    s = 1
    for i,chi in zip((0,2),signs):
        if z[i]==z[i+1] and chi==-1: return None,0
        if z[i]>z[i+1]:
            z[i],z[i+1] = z[i+1],z[i]
            s *= chi
    return tuple(z),s
@lru_cache(None)
def monbasis(d,e,signs):
    out = []
    for x in four(d):
        for y in four(e):
            z = tuple(zip(x,y))
            if tuple((i+j)%2 for i,j in z)==(0,0,1,1) and canon(z,signs)[0]==z:
                out.append(z)
    return tuple(out)
def direct(b,signs):
    index = {z:i for i,z in enumerate(monbasis(b,b,signs))}
    rows = []
    for dx,dy in product(range(b+1),repeat=2):
        k = dx+dy
        if not k or k%2: continue
        for z in monbasis(b-dx,b-dy,signs):
            a,c = Counter(),Counter()
            for j,(x,y) in enumerate(z):
                u,s = canon(z[:j]+((x+dx,y+dy),)+z[j+1:],signs)
                if s:
                    a[index[u]] += s
                    c[index[u]] += s*(x+y)
            A,C = clean(a),clean(c)
            if A or C: rows.append((A,C,k))
    return len(index),rows
for b in (5,6):
    blocks = []
    for signs in product((1,-1),repeat=2):
        n,rows = direct(b,signs)
        R,piv,cl = exact(n,rows)
        blocks.append((R,n,piv,cl))
    predicted = sum(n-R for a,B,L,n,R,p,c in data
                    if a==2 and sum(L)==2*b and not L[2] and L[1]<=b)
    assert sum(n-R for R,n,p,c in blocks)==predicted
    print("direct degree",(b,b),"++,+-,-+,-- (R,n,pivot,closure):",blocks,flush=True)
```
