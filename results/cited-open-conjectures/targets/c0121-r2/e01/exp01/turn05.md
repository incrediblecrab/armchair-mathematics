```python
from collections import Counter
import sympy as sp

A,B,C,D,E,F,r,s,t,k = sp.symbols("A B C D E F r s t k", integer=True)
z = (A,B,C,D,E,F)
m=r+s; N=m+t; X=A+B; h=X+C+E-m; L=m+C-F
Y=h-1-C; i=h-1-L; v=L-A; u=F-C-B+1
I=t+1-i; J=s+1-v; U=r-u
assert sp.expand(X-J-U)==0

# Check the coefficient formula directly by inverting the binomial choices.
# With K=e(d+1)+cf, Z=df and Q=aK+bZ, the three Ptolemy numerators
# are Q+eZ, Q+eK, K+d(d+1), respectively.
u0,v0,nK,nA,nC,nD=sp.symbols("u0 v0 nK nA nC nD",integer=True)
b0=m-u0-v0-nA
h0=nA+v0+nK
zforward=(nA,b0,nC,N-h0+nD,m-nA-b0+h0-nC,b0+u0+nC)
def eq(x,y): return sp.expand(x-y)==0
for inverse,choice in zip((F-C-B,L-A,h-L,A,C,D-N+h),
                          (u0,v0,nK,nA,nC,nD)):
    assert eq(inverse.xreplace(dict(zip(z,zforward))),choice)
assert eq((N-F).xreplace(dict(zip(z,zforward))),h0-nC+t-nK)
print("G: recovered all six binomial choices and the (d+1) multiplicity")

# Factorial ledger for symbolic binomial identities, including the coupled
# binary Pascal index k. A positive entry is a numerator factorial.
def ledger(*entries):
    a=Counter()
    for x,w in entries: a[sp.expand(x)]+=w
    return {x:w for x,w in a.items() if w}
def binlegs(n,x): return ((n,1),(x,-1),(n-x,-1))
def riselegs(n,delta): return ((n+delta,1),(n,-1))

# After removing H=bin(r,u)bin(N-F,D-N+h-2), the Pascal sum is
# sum_{k=0,1} bin(t+k,i) bin(C+Y-1,C-1+k) bin(s+1-k,v) bin(X-k,A).
# For C>=1,L>=1 regroup into the paper's V and W_delta, not ratios
# between neighboring samples. These identities preserve zero extension:
# the negative factorial arguments in each original binomial denominator
# are precisely the V/W domain guards on the regrouped side.
assert ledger(*binlegs(t+k,i),*binlegs(C+Y-1,C-1+k)) == ledger(
    (t+k,1),*riselegs(i,L-1),(t+k-i,-1),(C-1+k,-1),(Y-k,-1))
assert ledger(*binlegs(s+1-k,v),*binlegs(X-k,A)) == ledger(
    (s+1-k,1),*riselegs(J-k,U),(v,-1),(A,-1),(B-k,-1))
assert ledger(*binlegs(X-k,A)) == ledger(*riselegs(B-k,A),(A,-1))
for q in (A,B):
    assert sp.diff(L,q)==0
    reciprocal_args=[t+k-i,C-1+k,Y-k]
    rising=[(i,L-1)]
    if q==A:
        reciprocal_args += [v,A,B-k]
        rising += [(J-k,U)]
    else:
        assert sp.diff(v,q)==0  # bin(s+1-k,v) depends on k only
        rising += [(B-k,A)]
    for arg in reciprocal_args+[x for x,_ in rising]:
        assert sp.diff(arg,k) in (-1,0,1)
        assert not any(sp.diff(arg,w,2) for w in (q,k))
        assert not sp.diff(arg,q,k)
    for _,degree in rising:
        assert not sp.diff(degree,q) and not sp.diff(degree,k)
    print(str(q),"binary summation certificate: W degrees",
          [sp.simplify(d) for _,d in rising],
          "; every V/W argument affine with k slope -1, 0 or 1")

# In c,e,f the two X-binomials are constants x0,x1. Factoring out
# bin(t+1,i) bin(s+1,v) (C+Y-1)!/(C!Y!) leaves this affine expression.
x0,x1=sp.symbols("x0 x1")
aff=C*x0*I/(t+1)+Y*x1*J/(s+1)
for q in (C,E,F):
    assert sp.diff(aff,q,2)==0
    assert not sp.diff(X,q) and not sp.diff(A,q)
    print(str(q),"affine factor slope:",sp.factor(sp.diff(aff,q)))
# The remaining factorial ratio is a constant times W_{Y-1}(C)
# along c if Y>=1, or W_{C-1}(Y) along e if C>=1; it is constant along f.
assert ledger((C+Y-1,1),(C,-1),(Y,-1)) == ledger(*riselegs(C,Y-1),(Y,-1))
assert ledger((C+Y-1,1),(C,-1),(Y,-1)) == ledger(*riselegs(Y,C-1),(C,-1))

# Verify the exceptional L=0 identity by the two Pascal recurrences:
# bin(t,i)bin(i,C)+bin(t,i-1)bin(i-1,C)
# = bin(t,C)[bin(t-C,i-C)+bin(t-C,i-1-C)].
for n in (i,i-1):
    assert ledger(*binlegs(t,n),*binlegs(n,C))==ledger(
        *binlegs(t,C),*binlegs(t-C,n-C))
# C=0: H*bin(t+1,i)*bin(s,v)*bin(X-1,A).
# Y=0: H*bin(t,i)*bin(s+1,v)*bin(X,A).
# At C=Y=0, feasibility forces A=v=i=0 and X>=J=s+1.
assert eq(C+Y-i,A+v)
# Check every binomial in the common factor and single-product boundary
# continuations is LC along the relevant directions: at least one of
# n,k,n-k is fixed, the others move with slope of magnitude at most one.
H=((r,u),(N-F,D-N+h-2))
def check_bin(pairs,dirs):
    for n,b in pairs:
        for q in dirs:
            slopes=[sp.diff(x,q) for x in (n,b,n-b)]
            assert 0 in slopes and all(x in (-1,0,1) for x in slopes)
check_bin(H,z)
check_bin(((t+1,i),(s,v),(X-1,A)),(A,B,D,E,F))
check_bin(((t,i),(s+1,v),(X,A)),(C,))
check_bin(((t,C),(t+1-C,i-C)),(B,))
check_bin(((t+1,i),(s+1,v)),(C,E,F))
print("Exceptional faces checked: C=0, Y=0, L=0; d varies only in H.")
print("Conclusion: the binary summation lemma covers a,b; a product of LC "
      "factors covers c,d,e,f. Together with interval support, this rules "
      "out the proposed family for all nonnegative powers.")
```
