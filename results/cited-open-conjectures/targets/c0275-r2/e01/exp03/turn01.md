```python
from itertools import combinations as comb, permutations as perm, product
from collections import defaultdict, Counter
from math import prod, isqrt
import numpy as np
from pysat.solvers import Solver
from sympy import nextprime

# Edge 4*i+j goes from left vertex i to right vertex 3+j.
# Cycle IDs start at 1, in increasing order of unsigned support bitmask.
# Each cycle vector has first nonzero entry +1.
n, full = 12, 4095
def bits(m):
    return [i for i in range(n) if m >> i & 1]

def subs(m):
    a = m
    while True:
        yield a
        if not a:
            break
        a = (a-1) & m

def graphic_rank(m):
    parts = [1 << i for i in range(7)]
    r = 0
    for e in bits(m):
        a, b = parts[e//4], parts[3+e%4]
        if a != b:
            r += 1
            for v in range(7):
                if (a | b) >> v & 1:
                    parts[v] = a | b
    return r

rk = [graphic_rank(m) for m in range(4096)]
by_mask = {}
for k in (2, 3):
    for L in perm(range(3), k):
        for R in perm(range(4), k):
            v = [0]*n
            for i in range(k):
                v[4*L[i]+R[i]] = 1
                v[4*L[(i+1)%k]+R[i]] = -1
            a = next(x for x in v if x)
            m = sum(1 << e for e,x in enumerate(v) if x)
            w = tuple(a*x for x in v)
            assert by_mask.setdefault(m, w) == w
cm = [0] + sorted(by_mask)
C = [(0,)*n] + [by_mask[m] for m in cm[1:]]
ids = list(range(1, len(C)))
assert len(ids) == 42
idx = {m:i for i,m in enumerate(cm)}
code = {i:sum(x*16**e for e,x in enumerate(C[i])) for i in ids}
code.update({-i:-code[i] for i in ids})
def normalized(lits):
    t = sorted(lits, key=abs)
    return tuple(t if t[0] > 0 else [-x for x in t])

# Independently evaluate (2) by the characteristic-polynomial subset expansion.
def dual_mu(K):
    return (-1)**(K.bit_count()-rk[K]) * sum(
        (-1)**a.bit_count() for a in subs(K) if rk[K^a] == (K^a).bit_count())

expo = Counter()
for K in range(full):
    if any(rk[K | (1 << e)] == rk[K] for e in bits(full^K)):
        continue
    if any(rk[K ^ (1 << e)] != rk[K] for e in bits(K)):
        continue
    beta = (-1)**(5-rk[K]) * sum(
        (-1)**a.bit_count() * (6-rk[K|a]) for a in subs(full^K))
    if beta:
        expo[(full^K).bit_count()] += beta*dual_mu(K)
rhs = prod(((4**k-1)//3)**v for k,v in expo.items())
p0 = 1000003
print("RHS exponents:", sorted(expo.items()), "bounded count:", dual_mu(full),
      "RHS(2) mod", p0, "=", rhs % p0, flush=True)

# A rank-two cographic contraction has two or three antipodal pairs.
# Its cocircuits are the cycles in a nullity-two support. In the three-pair
# case the two forbidden sign patterns are the signed dependence and its negative.
circles = {tuple(i for i in ids if not cm[i] & ~u)
           for u in range(4096) if u.bit_count()-rk[u] == 2}
forbid = set()
for circle in circles:
    assert len(circle) in (2,3)
    if len(circle) == 3:
        a,b,c = circle
        rel, = [(a,s*b,t*c) for s,t in product((1,-1), repeat=2)
                if code[a]+s*code[b]+t*code[c] == 0]
        forbid.add(rel)
print("Rank-two circles by size:", dict(Counter(map(len,circles))),
      "forbidden antipodal pairs:", len(forbid), flush=True)

# Exact local height constraints. On a maximal flat set the forest heights to
# zero. All minimal dependencies among the remaining rows are obtained as
# cofactor dependencies on d+1 rows of rank d, padding a circuit if necessary.
def det(A):
    k = len(A)
    if k == 0: return 1
    if k == 1: return A[0][0]
    if k == 2: return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    if k == 3:
        (a,b,c),(d,e,f),(g,h,i) = A
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j,x in enumerate(A[0]) if x)

flats = [full ^ sum(1 << (4*i+j) for j in range(4)) for i in range(3)]
flats += [full ^ sum(1 << (4*i+j) for i in range(3)) for j in range(4)]
locals_ = []
for K in flats:
    forest = 0
    for e in bits(K):
        a = forest | (1 << e)
        if rk[a] > rk[forest]:
            forest = a
    chords = bits(K^forest)
    d = len(chords)
    I = [i for i in ids if not cm[i] & ~K]
    rows = [tuple(C[i][e] for e in chords) for i in I]
    minors, bases, inv = {}, [], []
    for B in comb(range(len(I)),d):
        A = [rows[i] for i in B]
        m = minors[B] = det(A)
        if m:
            bases.append(B)
            inv.append([[((1 if m>0 else -1)*(-1)**(i+j)*
                          det([r[:i]+r[i+1:] for r in A[:j]+A[j+1:]]))
                         for j in range(d)] for i in range(d)])
    for J in comb(range(len(I)),d+1):
        coeff = [(-1)**j*minors[J[:j]+J[j+1:]] for j in range(d+1)]
        if any(coeff):
            forbid.add(normalized(I[i]*(1 if a>0 else -1)
                                  for i,a in zip(J,coeff) if a))
    locals_.append((K,I,chords,np.array(rows),np.array(bases),np.array(inv)))

def local_certificates(s):
    out = []
    for K,I,chords,A,B,adj in locals_:
        signs = np.array([s[i] for i in I])
        candidates = np.einsum('bij,bj->bi',adj,signs[B])
        good = np.flatnonzero(np.all((candidates @ A.T)*signs > 0,axis=1))
        assert len(good), ("missing local height", K)
        h = [0]*n
        for e,v in zip(chords,candidates[good[0]]):
            h[e] = int(v)
        assert all(s[i]*sum(x*y for x,y in zip(C[i],h)) >= 1 for i in I)
        out.append((hex(K),tuple(h[e] for e in chords)))
    return out

# Hash signed pair sums against signed pairs/triples. Taking the two smallest
# IDs on the pair side and fixing the first sign removes all duplicate splits.
pairs = defaultdict(list)
for a,b in comb(ids,2):
    for y in (b,-b):
        pairs[code[a]+code[y]].append((a,y))
trades = set()
for k in (2,3):
    for tail in comb(ids,k):
        for signs in product((1,-1),repeat=k):
            T = tuple(a*s for a,s in zip(tail,signs))
            for a,b in pairs.get(-sum(code[x] for x in T),()):
                if abs(b) >= tail[0]:
                    continue
                u = cm[a] | cm[abs(b)]
                for i in tail:
                    u |= cm[i]
                if rk[u] == 6:
                    trades.add((a,b)+T)

actions = []
for L in perm(range(3)):
    for R in perm(range(4)):
        ep = [4*L[e//4]+R[e%4] for e in range(n)]
        act = {}
        for i in ids:
            es = bits(cm[i])
            j = idx[sum(1 << ep[e] for e in es)]
            pol = C[i][min(es,key=ep.__getitem__)]
            act[i],act[-i] = pol*j,-pol*j
        actions.append(act)
unseen = trades.copy()
reps = []
for T in sorted(trades,key=lambda x:(len(x),x)):
    if T in unseen:
        orbit = {normalized(g[x] for x in T) for g in actions}
        assert orbit <= trades
        unseen.difference_update(orbit)
        reps.append((T,len(orbit)))
clauses = []
for f in sorted(forbid):
    clauses.extend((list(f),[-x for x in f]))
solver = Solver(name='g3', bootstrap_with=clauses)
viable = [(T,z) for T,z in reps if solver.solve(assumptions=list(T))]
for k in (4,5):
    print("trade size",k,"labeled up to reversal / orbits / extendible orbits / extendible labeled:",
          sum(len(t)==k for t in trades),sum(len(t)==k for t,z in reps),
          sum(len(t)==k for t,z in viable),sum(z for t,z in viable if len(t)==k),
          flush=True)

# A finite vertex has exactly one spanning tree as its zero set. At a tree,
# the sign on a chord is forced by its lifted fundamental circuit (c,-s_c).
# All 2^6 completions are incident topes. A tope is bounded iff no nonzero
# graphical covector at infinity lies below it, i.e. iff it has no directed cut.
trees = [u for u in range(4096) if u.bit_count()==rk[u]==6]
verts = []
for tree in trees:
    fund = []
    for e in bits(full^tree):
        i, = [i for i in ids if not cm[i] & ~(tree|(1<<e))]
        fund.append((e,i,C[i][e]))
    verts.append((tree,list(subs(tree)),fund))
cuts = set()
for U in range(1,127,2):
    a = b = 0
    for e in range(n):
        l,r = (U >> (e//4)) & 1,(U >> (3+e%4)) & 1
        if l>r: a |= 1<<e
        if l<r: b |= 1<<e
    cuts.add((a|b,a,b))
strong = [all((t&u) not in (a,b) for u,a,b in cuts) for t in range(4096)]
dimweight = np.array([3**(6-u.bit_count()) if u.bit_count()<=6 else 0
                      for u in range(4096)],dtype=np.int64)
distfactor = np.array([(-2)**u.bit_count() for u in range(4096)],dtype=np.int64)

def face_matrix(s):
    incident = defaultdict(list)
    for tree,sub,fund in verts:
        fixed = sum(1<<e for e,i,a in fund if s[i]*a>0)
        for t in sub:
            incident[fixed|t].append(sub)
    B = sorted(t for t in incident if strong[t])
    assert len(B)==dual_mu(full)==96
    H = np.zeros((len(B),4096),dtype=np.int64)
    for k,t in enumerate(B):
        for sub in incident[t]:
            H[k,sub] = dimweight[sub]
    # Superset sum counts each common face once by its exact zero set J.
    # A face of P is also below Q exactly when J contains their separation set.
    for e in range(n):
        w = 1<<e
        V = H.reshape(len(B),-1,2*w)
        V[:,:,:w] += V[:,:,w:]
    sep = np.bitwise_xor.outer(B,B)
    S = H[np.arange(len(B))[:,None],sep]*distfactor[sep]
    assert np.array_equal(S,S.T)
    return S,len(incident)

def moddet(S,p):
    A = S % p
    v = 1
    for j in range(len(A)):
        nz = np.flatnonzero(A[j:,j])
        if not len(nz): return 0
        k = j+int(nz[0])
        if k != j:
            A[[j,k]] = A[[k,j]]
            v = -v
        x = int(A[j,j])
        v = v*x % p
        f = A[j+1:,j]*pow(x,-1,p) % p
        A[j+1:,j+1:] = (A[j+1:,j+1:]-f[:,None]*A[j,j+1:]) % p
    return v

def integer_det(S):
    bound = prod(isqrt(sum(int(x)**2 for x in row))+1 for row in S)
    m,x,p,count = 1,0,p0,0
    while m <= 2*bound:
        a = moddet(S,p)
        if not count: first = a
        x += m*(((a-x)*pow(m,-1,p)) % p)
        m *= p
        p = int(nextprime(p))
        count += 1
    return (x if 2*x<=m else x-m),first,count

tested = 0
while tested < 8:
    old = tested
    for T,z in viable:
        if not solver.solve(assumptions=list(T)):
            continue
        model = set(solver.get_model())
        s = [0]+[1 if i in model else -1 for i in ids]
        assert all(s[abs(x)]*x>0 for x in T)
        assert all(sum((1 if x>0 else -1)*C[abs(x)][e] for x in T)==0
                   for e in range(n))
        certs = local_certificates(s)
        solver.add_clause([-i*s[i] for i in ids])
        S,nf = face_matrix(s)
        value,first,count = integer_det(S)
        tested += 1
        mask = sum(1<<(i-1) for i in ids if s[i]>0)
        print("candidate",tested,"positive cycle bits",hex(mask),"zero sum",T,
              "feasible/bounded", (nf,len(S)), "det/RHS residues",(first,rhs%p0),
              "exact integer equality at q=2",value==rhs,"CRT primes",count,flush=True)
        if tested==1 or value!=rhs:
            print("local integer heights (flat mask, heights on increasing nonforest edges;"
                  " greedy increasing forest has height zero):",certs,flush=True)
        if value!=rhs:
            print("UNEQUAL EXACT INTEGERS:",value,rhs,flush=True)
        if tested==8: break
    if tested==old: break
print("Finished; distinct sign tables tested:",tested,flush=True)
solver.delete()
```
