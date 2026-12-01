```python
from itertools import product
from math import comb

# Theorem 4.9 followed by flag h-to-f inversion: W[M] is the
# gamma-vector contribution of one chain with proper-rank mask M.
W = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    for M in range(64):
        if not (M & S):
            W[M][S.bit_count()] += (-1)**(6-S.bit_count()-M.bit_count())

def flag_polynomial(k):
    # A proper flat is a product flat of D x U_{6,s}, D = T_6(U_{k,p} x B_q).
    # If D is not at its top, its component ranks i,j satisfy i+j <= 5.
    # i=k and h=6 denote the uniform tops, not subsets of sizes k and 6.
    states = [(i+j+h,i,j,h) for i in range(k+1) for j in range(6-i)
              for h in range(7-i-j)]
    states += [(6,k,6,0)]  # artificial j=6 marks the top of D
    states.sort()
    above = [[v for v in states if v[0]>r and v[1]>=i and v[2]>=j and v[3]>=h]
             for r,i,j,h in states]
    successors = dict(zip(states,above))
    raw = {}
    def visit(t,mask,I,J,L,weight):
        # I,J,L are largest explicitly chosen subset sizes before any top.
        # This chain contributes weight * C(p,I) C(q,J) C(s,L).
        row = raw.setdefault((I,J,L),[0]*4)
        for e,w in enumerate(W[mask]):
            row[e] += w*weight
        for v in successors[t]:
            r,i,j,h = v
            ni = I if i==k else i
            nj = J if j==6 else j
            nl = L if h==6 else h
            assert ni+nj+nl <= r
            visit(v,mask | (1<<(r-1)),ni,nj,nl,
                  weight*comb(ni,I)*comb(nj,J)*comb(nl,L))
    visit(states[0],0,0,0,0,1)
    return raw

def shift(raw,p0,q0,s0):
    # Vandermonde, not interpolation: rewrite in the basis
    # C(p-p0,i) C(q-q0,j) C(s-s0,l).
    out = {}
    for (I,J,L),g in raw.items():
        for i,j,l in product(range(I+1),range(J+1),range(L+1)):
            w = comb(p0,I-i)*comb(q0,J-j)*comb(s0,L-l)
            row = out.setdefault((i,j,l),[0]*4)
            for e in range(4):
                row[e] += w*g[e]
    return {key:tuple(row) for key,row in out.items() if any(row)}

def evaluate(rows,p,q,s):
    return tuple(sum(comb(p,i)*comb(q,j)*comb(s,l)*g[e]
                     for (i,j,l),g in rows.items()) for e in range(4))

def disc(g):
    d,c,b,a=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def margins(g):
    A,B,C,D=g
    return (A,A-B+C-D,-125*A+25*B-5*C+D,D)

for k in (3,4,5):
    raw = flag_polynomial(k)
    for t in (0,1):
        coeff = shift(raw,k+t,6-k+t,6+t)
        m = [margins(g) for g in coeff.values()]
        print("k, excess origin, #nonzero, minima (g0,G(-1),-125G(-1/5),g3):",
              k,t,len(m),tuple(map(min,zip(*m))))
        print("  constant Newton row:",coeff[0,0,0])
        if t==1:
            assert tuple(map(min,zip(*m))) == (1,113,211,61)
        cases=[]
        for a,b,c in product((1,3,9,27),repeat=3):
            g=evaluate(raw,k+a,6-k+b,6+c)
            assert g == evaluate(coeff,a-t,b-t,c-t)
            cases.append((disc(g),(a,b,c),g))
        if t==1:
            print("  grid D>0 count and minimum:",sum(D>0 for D,_,_ in cases),min(cases))
```
