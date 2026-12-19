```python
from math import comb, gcd, isqrt
from time import monotonic
from itertools import product
from importlib.util import find_spec
import signal
import sympy as sp

# Look farther into a flat run without materializing its frontier.
# For a block of endpoint bits x, pull a necessary remaining-lattice
# condition back to a full-rank lattice of x's, then intersect that
# lattice with the Boolean cube by exact sphere enumeration.
backend = "sympy"
if find_spec("fpylll"):
    try:
        from fpylll import IntegerMatrix, LLL
        backend = "fpylll"
    except ImportError:
        pass
if backend == "sympy" and find_spec("flint"):
    from flint import fmpz_mat
    backend = "flint"
print("LLL_backend", backend, flush=True)

def modrows(n,a,b):
    # For p > n/2 and t=n-p in [a,b), every unassigned child column
    # at k=b,...,n-1-b vanishes mod p. Lucas gives the two endpoint
    # coefficients from row t. These four tests are projections of the
    # same remaining-lattice condition, in the child moment coordinates.
    R = []
    for p0 in sp.primerange(max(n//2+1,n-b+1),n-a+1):
        p = int(p0)
        t = n-p
        cols = []
        for i in range(a,b):
            for k,j in ((i,i),(n-1-i,i+1)):
                w = ((-1 if k&1 else 1)*comb(t,j))%p if j<=t else 0
                cols.append(tuple(w*pow(k,h,p)%p for h in range(4)))
        R += [(p,list(row)) for row in zip(*cols)]
    return R

def kernel(m,R):
    B = [[int(i==j) for j in range(m)] for i in range(m)]
    index = 1
    for p,v in R:
        s = [sum(x*y for x,y in zip(row,v))%p for row in B]
        opts = [j for j,z in enumerate(s) if z]
        if not opts:
            continue
        j = min(opts,key=lambda j:(sum(abs(x) for x in B[j]),-j))
        piv = B[j]
        inv = pow(s[j],-1,p)
        for h,z in enumerate(s):
            if z and h!=j:
                c = z*inv%p
                if 2*c>p:
                    c -= p
                B[h] = [x-c*y for x,y in zip(B[h],piv)]
        B[j] = [p*x for x in piv]
        index *= p
    return B,index

def lll(B):
    B = sorted(B,key=lambda r:sum(x*x for x in r))
    if backend == "fpylll":
        A = IntegerMatrix.from_matrix(B)
        LLL.reduction(A)
        return [[int(A[i,j]) for j in range(A.ncols)] for i in range(A.nrows)]
    if backend == "flint":
        return [list(map(int,r)) for r in fmpz_mat(B).lll().tolist()]
    return [list(map(int,r)) for r in sp.Matrix(B).lll(delta=sp.Rational(3,4)).tolist()]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def exact_gs(B):
    # d[k] = leading Gram determinant; U[k] = d[k-1] * b_k^*.
    m = len(B)
    G = [[dot(B[i],B[j]) for j in range(i+1)] for i in range(m)]
    U = [r[:] for r in B]
    d = []; prev = 1
    for k in range(m):
        p = G[k][k]
        assert p>0
        d.append(p)
        for i in range(k+1,m):
            z = G[i][k]
            for j in range(k+1,i+1):
                G[i][j] = (p*G[i][j]-z*G[j][k])//prev
            U[i] = [(p*x-z*y)//prev for x,y in zip(U[i],U[k])]
        prev = p
    return U,d

class Budget(Exception):
    pass

def alarm(sig,frame):
    raise Budget("clock")

signal.signal(signal.SIGALRM,alarm)

def boolean_vectors(B,U,d,limit,all_matches=False):
    m = len(B); nodes = 0; found = []
    # Doubled center: free coordinates have center 1; fixed bits center
    # 0 or 2. Radius^2 = number of free coordinates, so integer points
    # in the ball are exactly the doubled admissible Boolean vectors.
    def visit(k,y,budget,center):
        nonlocal nodes
        nodes += 1
        if nodes>limit:
            raise Budget("sphere_nodes")
        if k<0:
            x = tuple((c-h)//2 for c,h in zip(center,y))
            assert all(i in (0,1) for i in x) and (x[0] or x[1])
            found.append(x)
            return not all_matches
        prev = d[k-1] if k else 1
        h = dot(U[k],y)
        r = isqrt(budget*prev)
        scale = 2*d[k]
        lo = -((r-h)//scale)
        hi = (h+r)//scale
        near = (h+d[k])//scale
        for off in range(max(near-lo,hi-near)+1):
            for z in ((near,) if off==0 else (near-off,near+off)):
                if lo<=z<=hi:
                    num = budget*prev-(h-z*scale)**2
                    left,rem = divmod(num,d[k])
                    assert not rem and left>=0
                    yy = [x-2*z*v for x,v in zip(y,B[k])] if z else y
                    if visit(k-1,yy,left,center):
                        return True
        return False

    for fixed in ((1,),(0,1)):
        center = [2*v for v in fixed]+[1]*(m-len(fixed))
        if visit(m-1,center,(m-len(fixed))*d[-1],center):
            break
    return found,nodes

def attempt(n,a,b,nodecap,all_matches=False):
    R = modrows(n,a,b)
    m = 2*(b-a)
    B,I = kernel(m,R)
    B = lll(B)
    U,d = exact_gs(B)
    assert d[-1] == I*I
    assert all(not dot(w,row)%p for w in B for p,row in R)
    ans,nodes = boolean_vectors(B,U,d,nodecap,all_matches)
    return ans,nodes,I.bit_length()-1

# Small independent oracle: actual binom(n,k), not the Lucas coefficients.
checks = local_matches = 0
for n in (19,24,39):
    for a in range(0,n//2-5,2):
        b=a+4
        ps=list(sp.primerange(max(n//2+1,n-b+1),n-a+1))
        ks=[k for i in range(a,b) for k in (i,n-1-i)]
        C=[tuple((-1)**(k&1)*comb(n,k)*k**h for k in ks) for h in range(4)]
        ref={x for x in product((0,1),repeat=len(ks)) if any(x[:2])
             and all(dot(row,x)%p==0 for p in ps for row in C)}
        ans,nodes,e=attempt(n,a,b,100000,True)
        assert set(ans)==ref and len(ans)==len(ref)
        checks+=1; local_matches+=len(ref)
print("exact_Boolean_lattice_oracles",checks,"positive_block_vectors",local_matches,flush=True)

deadline=monotonic()+240
for a in (3054,201,3,378,1247,2571,911,3053,4,50):
    if monotonic()+4>=deadline:
        break
    n=8194
    # Try windows just after new prime constraints have become available.
    options=[]
    for b in range(a+18,a+54):
        if not sp.isprime(n-b+1):
            continue
        R=modrows(n,a,b)
        m=2*(b-a)
        bits=sum(p.bit_length()-1 for p,v in R if any(v))
        options.append((b,bits/m))
    if not options:
        continue
    ranked=sorted(options,key=lambda o:(o[1]<2.6,o[0] if o[1]>=2.6 else -o[1]))
    for b,ratio in ranked[:2]:
        if monotonic()+3>=deadline:
            break
        tic=monotonic()
        signal.setitimer(signal.ITIMER_REAL,min(22,deadline-tic))
        try:
            ans,nodes,e=attempt(n,a,b,90000)
            print("n",n,"first_nonzero_pair",a,"end_exclusive",b,
                  "dimension",2*(b-a),"floor_log2_index",e,
                  "status","LOCAL_MATCH_ONLY" if ans else "ROOT_EXHAUSTED",
                  "exact_sphere_nodes",nodes,"seconds",round(monotonic()-tic,2),flush=True)
            if not ans:
                break
        except Budget as ex:
            print("n",n,"a",a,"b",b,"CUTOFF",str(ex),
                  "seconds",round(monotonic()-tic,2),flush=True)
        except (OverflowError,AssertionError) as ex:
            print("n",n,"a",a,"b",b,"ARITHMETIC_CHECK_FAILED_NO_CONCLUSION",
                  type(ex).__name__,str(ex),flush=True)
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
```
