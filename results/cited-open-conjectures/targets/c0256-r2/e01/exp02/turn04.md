```python
from itertools import combinations_with_replacement
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Is the mod-8 pullback even the unique maximizer in these families?
# At high odd density equality is rigid by the paper's proof. Test the
# complementary low-odd regime with >= in place of strict improvement.
start = monotonic()

def positions(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def run(B):
    D = 3*B
    n = 8*D
    V = list(range(n))
    even = [i for i in V if i//D%2 == 0]
    odd = [i for i in V if i//D%2 == 1]
    bit = [1 << i for i in V]
    exclude = bit[0] | bit[D-1]

    def cell(g,t):
        return bit[(g%8)*D+t%D]

    def residue(i,R):
        g,t = divmod(i,D)
        return g + 8*((2*(-R*t-g))%3)

    pair = {(i,j):(cell(i//D+j//D,i%D+j%D),cell(i//D+j//D,i%D+j%D+1))
            for i,j in combinations_with_replacement(V,2)}

    def edges(active,cap):
        for i,j,k in combinations_with_replacement(active,3):
            s = bit[i]|bit[j]|bit[k]
            g,t = i//D+j//D+k//D,i%D+j%D+k%D
            p,q,r = pair[i,j],pair[i,k],pair[j,k]
            for e in (s|cell(g,t)|p[0]|q[0]|r[0],
                      s|cell(g,t+2)|p[1]|q[1]|r[1]):
                if not e&exclude and e.bit_count() <= cap:
                    yield e
            s |= cell(g,t+1)
            if not s&exclude:
                for a in p:
                    for b in q:
                        w = s|a|b
                        if not w&exclude and w.bit_count() <= cap:
                            for c in r:
                                e = w|c
                                if not e&exclude and e.bit_count() <= cap:
                                    yield e

    class Search:
        def __init__(self,vertices):
            self.s = Solver(name='cadical195')
            self.active = [i for i in vertices if not bit[i]&exclude]
            self.s.add_clause([-1])
            self.s.add_clause([-D])
            self.top = n
            self.trees = {}
            for e in sorted(set(edges(self.active,5)),key=int.bit_count):
                self.forbid(e)

        def forbid(self,e):
            self.s.add_clause([-i-1 for i in positions(e)])

        def ge(self,ls,k):
            if k<=0:
                return []
            key = tuple(ls)
            if key not in self.trees:
                t = ITotalizer(lits=[-l for l in ls],ubound=len(ls),top_id=self.top)
                self.top = t.top_id
                self.s.append_formula(t.cnf.clauses)
                self.trees[key] = t
            return [-self.trees[key].rhs[len(ls)-k]]

        def decide(self,asm):
            while monotonic()-start < 270:
                self.s.conf_budget(3000)
                v = self.s.solve_limited(assumptions=asm)
                if v is None:
                    continue
                if not v:
                    return 'UNSAT',0
                model = set(self.s.get_model())
                a = [i for i in self.active if i+1 in model]
                m = sum(bit[i] for i in a)
                bad = set()
                for e in edges(a,7):
                    if e&m == e:
                        bad.add(e)
                        if len(bad) >= 500:
                            break
                if not bad:
                    return 'SAT',m
                for e in bad:
                    self.forbid(e)
            return 'UNKNOWN',0

        def close(self):
            self.s.delete()
            for t in self.trees.values():
                t.delete()

    E = [i+1 for i in even]
    O = [i+1 for i in odd]
    P = Search(even)
    status,_ = P.decide(P.ge(E,7*B+1))
    print("B",B,"even >=",7*B+1,status,flush=True)
    P.close()
    if status != 'UNSAT':
        return

    # Turn 3's saturation argument works for every D=3B: if exactly
    # 8B odd cells are present, an even doubling pair forces the odd
    # count to be a multiple of D, impossible. Check its layer count cap.
    evsat = max(a+b+c for a in range(2*D+1) for b in range(D+1)
                for c in range(D+1) if 16*B+2*a<=8*D and a+2*b<=2*D
                and b+c<=D and 2*c<=D)
    cellcap = max(15*B-1,8*B+evsat)
    print("B",B,"low-odd cell cap",cellcap,flush=True)
    rows = []
    for R,H in ((16,256),(8,512)):
        q = H//24
        assert 3*(q*(8*B+1)+max(0,8*B+1-(24-R)*B//2)) > B*H
        for k in range(cellcap,0,-1):
            need = 5*B*H//8-q*k
            if need > min(B*R,k):
                break
            rows.append((R,H,k,need))
    if not rows:
        print("B",B,"equality excluded by weights alone",flush=True)
        return
    P = Search(V)
    for l in P.ge([-i for i in E],len(E)-7*B):
        P.s.add_clause([l])
    for R,H,k,need in rows:
        bon = [i+1 for i in V if residue(i,R)<R]
        ocap = 8*B - (k>8*B+evsat)
        asm = (P.ge([i+1 for i in V],k)+P.ge(bon,need)+P.ge(O,k-7*B)
               +P.ge([-i for i in O],len(O)-ocap))
        status,m = P.decide(asm)
        print("B,H,cells,bonus at equality",B,H,k,need,status,
              "elapsed",round(monotonic()-start,1),flush=True)
        if status == 'SAT':
            mask = {(i%D%B,residue(i,R)) for i in positions(m)}
            A = sum(1 << x for x in range(B*H) if (x//H,(x%H)%24) in mask)
            N = B*H
            full = (1<<N)-1
            def shift(v,k):
                return (v>>k)|((v<<(N-k))&full)
            cubes = 0
            for x in positions(A):
                F = A & shift(A,x)
                for y in positions(F):
                    cubes += (F & shift(F,y)).bit_count()
            print("DIRECT",N,A.bit_count(),cubes,sorted(mask),flush=True)
            assert not cubes and 8*A.bit_count() >= 5*N
            break
    P.close()

for B in (1,2,4,8):
    run(B)
```
