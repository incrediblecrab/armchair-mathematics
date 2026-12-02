```python
from itertools import combinations_with_replacement
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Extend the same mask search to eight blocks. Encode a cell (j,a) by
# (g,t), where g=a mod 8, t=j mod B, and R*t+a=0 mod 3.
# Carries now add 1 to t and nothing to g, for either value of R.
B = 8
D = 3*B
n = 8*D
start = monotonic()
end = start + 276
bits = [1 << i for i in range(n)]
def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cell(g,t):
    return bits[(g%8)*D+t%D]

def residue(i,R):
    g,t = divmod(i,D)
    return g + 8*((2*(-R*t-g))%3)

even = [i for i in range(n) if (i//D)%2 == 0]
odd = [i for i in range(n) if (i//D)%2 == 1]
excluded = bits[0] | bits[D-1]
pairs = {}
for i,k in combinations_with_replacement(range(n),2):
    g,t = divmod(i,D)
    h,u = divmod(k,D)
    pairs[i,k] = cell(g+h,t+u),cell(g+h,t+u+1)

def edges(active, maxsize=7):
    for i,k,l in combinations_with_replacement(active,3):
        g = i//D+k//D+l//D
        t = i%D+k%D+l%D
        f = bits[i] | bits[k] | bits[l]
        p,q,r = pairs[i,k],pairs[i,l],pairs[k,l]
        for e in (f|cell(g,t)|p[0]|q[0]|r[0],
                  f|cell(g,t+2)|p[1]|q[1]|r[1]):
            if not e & excluded and e.bit_count() <= maxsize:
                yield e
        f |= cell(g,t+1)
        if not f & excluded:
            for a in p:
                for b in q:
                    w = f|a|b
                    if not w & excluded and w.bit_count() <= maxsize:
                        for c in r:
                            e = w|c
                            if not e & excluded and e.bit_count() <= maxsize:
                                yield e

def check_actual(mask,H):
    N = B*H
    R = H%24
    selected = {(i%D%B, residue(i,R)) for i in indices(mask)}
    A = sum(1 << x for x in range(N) if (x//H,(x%H)%24) in selected)
    full = (1 << N)-1
    def shift(v,k):
        return (v >> k) | ((v << (N-k)) & full)
    cubes = 0
    for x in indices(A):
        F = A & shift(A,x)
        for y in indices(F):
            cubes += (F & shift(F,y)).bit_count()
    print("DIRECT",B,H,N,A.bit_count(),cubes,sorted(selected),flush=True)
    assert cubes == 0 and 8*A.bit_count() > 5*N

class Problem:
    def __init__(self,V):
        self.V = V
        try:
            self.s = Solver(name='cadical195')
        except Exception:
            self.s = Solver(name='glucose4')
        self.top = n
        self.trees = []
        self.cache = {}
        self.s.add_clause([-1])
        self.s.add_clause([-D])
        active = [i for i in V if not bits[i]&excluded]
        short = set(edges(active,5))
        for e in sorted(short,key=int.bit_count):
            self.s.add_clause([-i-1 for i in indices(e)])
        print("initialized",len(V),"cells,",len(short),"short edges, elapsed",
              round(monotonic()-start,1),flush=True)

    def at_least(self,V,k,selected=True):
        if k <= 0:
            return []
        assert k <= len(V)
        key = tuple(V),selected
        if key not in self.cache:
            tr = ITotalizer(lits=[(-i-1 if selected else i+1) for i in V],
                            top_id=self.top,ubound=len(V))
            self.top = tr.top_id
            self.s.append_formula(tr.cnf.clauses)
            self.trees.append(tr)
            self.cache[key] = tr
        return [-self.cache[key].rhs[len(V)-k]]

    def decide(self,asm,deadline):
        while monotonic()<deadline:
            self.s.conf_budget(1800)
            b = self.s.solve_limited(assumptions=asm)
            if b is None:
                continue
            if not b:
                return False
            sel = set(l-1 for l in self.s.get_model() if 1<=l<=n)
            active = [i for i in self.V if i in sel]
            m = sum(bits[i] for i in active)
            bad = set()
            for e in edges(active):
                if e&m == e:
                    bad.add(e)
                    if len(bad) >= 3000:
                        break
            if not bad:
                return m
            for e in bad:
                self.s.add_clause([-i-1 for i in indices(e)])
        return None

    def close(self):
        self.s.delete()
        for tr in self.trees:
            tr.delete()

def status(v):
    return "UNKNOWN" if v is None else "UNSAT" if v is False else "SAT"

def run():
    # An even-layer bound is valid for the full graph without any hypothesis
    # on odd density. Probe it first to strengthen the full SAT instance.
    P = Problem(even)
    evcap = len(even)
    for k in (61,59,57,56):
        v = P.decide(P.at_least(even,k), min(start+63,monotonic()+20))
        print("even cells >=",k,status(v),
              v.bit_count() if type(v) is int else "",round(monotonic()-start,1),flush=True)
        if v is False:
            evcap = k-1
        if v is not False:
            break
    P.close()
    V = list(range(n))
    P = Problem(V)
    if evcap<len(even):
        for l in P.at_least(even,len(even)-evcap,False):
            P.s.add_clause([l])
    # By Proposition 2, a strict counterexample has fewer than N/3 odds.
    # For the cell-count test apply this as H tends to infinity at fixed R.
    # For each finite test verify the cap from minimum possible odd weight.
    for R,H in [(16,256),(8,512)]:
        K = 8*B+1
        assert (H//24)*K+max(0,K-B*(24-R)//2) > B*H//3
    for l in P.at_least(odd,len(odd)-8*B,False):
        P.s.add_clause([l])
    v = P.decide(P.at_least(V,15*B+1),min(end,monotonic()+85))
    print("B",B,"count >=",15*B+1,status(v),round(monotonic()-start,1),flush=True)
    if type(v) is int:
        H = 512
        while 8*sum(H//24+(residue(i,8)<8) for i in indices(v))<=5*B*H:
            H *= 4
        check_actual(v,H)
        return
    for R,H in [(16,256),(8,512)]:
        bon = [i for i in V if residue(i,R)<R]
        target = 5*B*H//8+1
        for k in range(15*B,-1,-1):
            need = target-(H//24)*k
            if need > min(len(bon),k):
                break
            if monotonic() >= end:
                return
            v = P.decide(P.at_least(V,k)+P.at_least(bon,need),
                         min(end,monotonic()+40))
            print("B,H,k,bonus",B,H,k,need,status(v),round(monotonic()-start,1),flush=True)
            if type(v) is int:
                check_actual(v,H)
                return
    P.close()
run()
```
