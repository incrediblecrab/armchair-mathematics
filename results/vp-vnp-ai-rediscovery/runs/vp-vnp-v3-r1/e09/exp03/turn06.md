```python
from itertools import product, permutations
from collections import Counter, defaultdict
import sympy as sp

t = sp.symbols("t:3")
X = sp.Matrix(3, 3, sp.symbols("x:9"))
I = sp.eye(3)
E = sp.zeros(3)
E[0, 1] = 1
D = sp.Poly((t[0]*I + t[1]*(I+E) + t[2]*X).det(), *t).coeff_monomial((1,1,1))
assert sp.expand(D - 2*sp.trace(X) + X[1,0]) == 0
print("Integer D =", D, "; mod 2 =", X[1,0])

# An entry is an F_2-linear polynomial in the tags, one bit per monomial.
# Dictionaries omit zero entries. Index 0 denotes the constant monomial.
def add(A, pos, w):
    A[pos] = A.get(pos, 0) ^ w
    if not A[pos]:
        del A[pos]

def build(clauses):
    occ = defaultdict(list)
    for k,(v,s) in enumerate(lit for clause in clauses for lit in clause):
        occ[v].append((k,s))
    L = 3*len(clauses)
    A = {k:{} for k in range(2*L)}
    for v,ks in occ.items():
        assert len(ks) >= 2
        for h,(k,s) in enumerate(ks):
            for b in (0,1):
                row = 2*k + 1 - (b if s else 1-b)
                col = ks[(h+b)%len(ks)][0]
                add(A[k], (row,col), 1 if h else 1 << (1+2*v+b))
    for j in range(len(clauses)):
        for q,choices in enumerate((((0,1),(1,1),(2,1)),((0,0),(2,0)),((1,0),(2,0)))):
            c = L+3*j+q
            for h,b in choices:
                add(A[c], (2*(3*j+h)+b,c), 1)
    return A, occ

# Quotient by the column vector of the rank-one clause slice, and delete
# its column. This preserves the mixed determinant (pivot and sign are 1).
def elim(A, k):
    assert A[k] and all(c==k and w==1 for (r,c),w in A[k].items())
    rs = sorted(r for r,c in A[k])
    p = rs[0]
    B = {}
    for h,H in A.items():
        if h==k: continue
        B[h] = {}
        for (r,c),w in H.items():
            if c==k: continue
            for i in (rs[1:] if r==p else [r]):
                add(B[h], (i,c), w)
    return B, p

def rank_gf2(rows):
    piv = {}
    for x in rows:
        while x:
            p = x.bit_length()-1
            if p not in piv:
                piv[p] = x
                break
            x ^= piv[p]
    return len(piv)

def sym_nullity(A, rows, keep_tags):
    # Unknown S[u,r]. For each u<v and color h, equate all tag
    # coefficients in (S A_h)[u,v] and (S A_h)[v,u].
    cols = sorted(A)
    n = len(cols)
    assert n == len(rows)
    rid = {r:i for i,r in enumerate(rows)}
    equations = defaultdict(int)
    for h,H in A.items():
        for (r,c),w in H.items():
            if not keep_tags:
                w = w.bit_count()%2
            for j,u in enumerate(cols):
                if u==c: continue
                z = w
                while z:
                    low = z & -z
                    equations[h,min(u,c),max(u,c),low] ^= 1 << (j*n+rid[r])
                    z ^= low
    return n*n-rank_gf2(equations.values())

def minor_screen(A, occ, L):
    # All coefficients lambda_h independent. In each indicated block only
    # the occurrence color k contributes, in two distinct columns.
    for v,ks in occ.items():
        C = {k for k,_ in ks}
        for h,(k,_) in enumerate(ks):
            j = k//3
            sub = [(g,r,c,w) for g,H in A.items() for (r,c),w in H.items()
                   if r//6==j and c in C]
            assert {g for g,*_ in sub} == {k}
            cs = [k,ks[(h+1)%len(ks)][0]]
            V = [dict((r,w) for _,r,c,w in sub if c==z) for z in cs]
            assert all(V) and V[0].keys().isdisjoint(V[1].keys())
            # This minor is a single nonzero tag monomial times lambda_k^2.
            assert all(w and w&(w-1)==0 for col in V for w in col.values())

profiles = Counter()
for signs in product(range(2),repeat=6):
    formula = [list(zip(vs,ps)) for vs,ps in
               [((0,1,2),signs[:3]),((2,0,1),signs[3:])]]
    A,occ = build(formula)
    L = 6
    # Every partial quotient on one instance; full and final on all signs.
    for mask in (range(1<<L) if not any(signs) else (0,(1<<L)-1)):
        B,rows = A,list(range(2*L))
        for j in range(L):
            if mask>>j&1:
                B,p = elim(B,L+j)
                rows.remove(p)
        minor_screen(B,occ,L)
        a,b = sym_nullity(B,rows,True),sym_nullity(B,rows,False)
        assert a==b==0
        profiles[len(B)] += 1
print("All protected occurrence minors passed; zero symmetrizer nullity both")
print("coefficientwise and at all tags=1. Counts by remaining size:", sorted(profiles.items()))

# A non-toy compiler family: one block is a uniquely-extended AND plus an
# output pin; duplicating each clause enforces >=2 occurrences even on
# auxiliaries. Independent blocks give arbitrarily many residual colors.
def R(x,y,z): return x+y+z==1
for x,y in product(range(2),repeat=2):
    fits = [(z,a,b,c) for z,a,b,c in product(range(2),repeat=4)
            if R(c,z,1-x) and R(b,z,1-y) and R(a,b,x)]
    assert len(fits)==1 and fits[0][0]==x*y
assert [(z,a,b,c) for z,a,b,c in product(range(2),repeat=4)
        if R(z,a,b) and R(z,b,c) and R(z,a,c)] == [(1,0,0,0)]
for true_pos in range(3):
    free = {(h,int(h==true_pos)) for h in range(3)}
    options = ({(0,1),(1,1),(2,1)},{(0,0),(2,0)},{(1,0),(2,0)})
    assert sum(all(e in opt for e,opt in zip(order,options))
               for order in permutations(free)) == 1
gate = [[(5,1),(2,1),(0,0)],[(4,1),(2,1),(1,0)],[(3,1),(4,1),(0,1)]]
pin = [[(2,1),(6,1),(7,1)],[(2,1),(7,1),(8,1)],[(2,1),(6,1),(8,1)]]
clauses = 2*(gate+pin)
A,occ = build(clauses)
L = 3*len(clauses)
rows = list(range(2*L))
for j in range(L):
    A,p = elim(A,L+j)
    rows.remove(p)
minor_screen(A,occ,L)
assert sym_nullity(A,rows,False)==0
print("Duplicated AND + output-pin compiler block:",2*L,"->",L,
      "colors, all residual occurrence minors protected.")
```
