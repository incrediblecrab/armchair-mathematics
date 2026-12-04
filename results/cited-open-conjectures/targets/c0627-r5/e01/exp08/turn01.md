```python
from itertools import product
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

q = 9
start = monotonic()

def residues(i, j, k, x, y):
    return ([(i+j-1)*x + (j+k-1)*y] +
            [-x]*i + [-x-y]*j + [-y]*k + [x, y])

def centered(v):
    return (v + q//2) % q - q//2

def exact_hit(i, j, k, caps):
    # Bit t denotes an attainable length, not an indexed-subsequence count.
    r = 1+i+j+k
    target = r*q
    mask = (1 << (target+1))-1
    def differences(ab):
        a,b = ab
        return sorted(range(-b,a+1), key=abs)
    for x, y in product(differences(caps[-2]), differences(caps[-1])):
        bits = 1
        for n,(v,(a,b)) in enumerate(zip(residues(i,j,k,x,y),caps)):
            lifts = (v,) if n >= r else range((v+b)%q-b,a+1,q)
            out = 0
            for d in lifts:
                lo, hi = abs(d), min(2*a-d,2*b+d)
                for t in range(lo,hi+1,2):
                    out |= bits << t
            bits = out & mask
            if not bits:
                break
        if bits >> target:
            return (x,y)
    return None

def base_cnf(r):
    m = r+2
    D = 4*(q-1)-r
    # Bit (s,h) means signed slot s has deficit at least h from q-1.
    def bit(s,h):
        return s*(q-1)+h
    n = 2*m*(q-1)
    clauses = [[-bit(s,h),bit(s,h-1)]
               for s in range(2*m) for h in range(2,q)]
    clauses += CardEnc.atmost(list(range(1,n+1)), D,
                              encoding=EncType.seqcounter).clauses
    return clauses,bit

def test(r,i,j,k,base,bit):
    D = 4*(q-1)-r
    # If d fits, its maximum padded length is at least
    # 2*(r+2)*(q-1) - sum(abs(d)) - 2*D. All lengths of its parity
    # between sum(abs(d)) and this bound are attained.
    cutoff = r*q-4*(q-1)
    seen = set()
    with Minisat22(bootstrap_with=base) as sat:
        for t in range(1,q//2+1):
            for x,y in ((t,0),(0,t),(t,-t),(t,t)):
                d = list(map(centered,residues(i,j,k,x,y)))
                L = sum(map(abs,d))
                for u,v in enumerate(d) if L%2 == 0 else [(-1,0)]:
                    if u >= 0:
                        if not v or L+q-2*abs(v)>cutoff:
                            continue
                        d[u] = v-q if v>0 else v+q
                    elif L>cutoff:
                        continue
                    for sign in (1,-1):
                        clause = tuple(bit(2*h+int(sign*z<0),q-abs(z))
                                       for h,z in enumerate(d) if z)
                        if clause not in seen:
                            seen.add(clause)
                            sat.add_clause(clause)
                    if u >= 0:
                        d[u] = v
            sat.conf_budget(1800)
            result = sat.solve_limited()
            if result is False:
                return "all",None
        if result is None:
            return "undecided",None
        model = set(sat.get_model())
        deficits = [sum(bit(s,h) in model for h in range(1,q))
                    for s in range(2*(r+2))]
        # Bring this model to exactly the required sequence length.
        rem = D-sum(deficits)
        for s in range(len(deficits)):
            inc = min(rem,q-1-deficits[s])
            deficits[s] += inc
            rem -= inc
        assert rem == 0
        caps = [(q-1-a,q-1-b) for a,b in zip(deficits[::2],deficits[1::2])]
        assert sum(a+b for a,b in caps) == (2*q-1)*r
        hit = exact_hit(i,j,k,caps)
        if hit is None:
            return "candidate",caps
        return "sample",(caps,hit)

for r in (5,7,11,13,17,19,23,25,29,31):
    base,bit = base_cnf(r)
    counts = dict(all=0,sample=0,undecided=0,candidate=0)
    unresolved = []
    for i in range(1,r-2):
        for j in range(1,r-1-i):
            k = r-1-i-j
            if i>k:  # exchanging I,K only interchanges the extra directions
                continue
            status, data = test(r,i,j,k,base,bit)
            counts[status] += 1
            if status != "all" and len(unresolved)<4:
                unresolved.append((i,j,k,status,data))
            if status == "candidate":
                print("CANDIDATE",q,r,(i,j,k),data,flush=True)
                raise SystemExit
            if monotonic()-start > 235:
                print("partial rank",r,counts,"examples",unresolved,flush=True)
                raise SystemExit
    print("q,r",q,r,"partition counts",counts,"unresolved examples",unresolved,flush=True)
```
