```python
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from hashlib import sha256
from time import monotonic

M = 512
def u(x):
    x %= M
    return min(x, M-x)

def run(o):
    start = monotonic()
    e, D = 641-o, 1024-3*o
    X = (5*o-1536+2)//3
    v0 = 129+(X+1)//2

    # P={k:k,2k in E}. Take K=P union -P: every member is active
    # on BOTH J and E. All lower bounds here count forced steps.
    # q=e-v odd indices in E, and at most 256-q signed odd steps
    # because their triples are distinct odd indices outside E.
    # Thus |P_even| >= (e+2v-512)-(256-q) = 2e+v-768.
    assert 2*e+v0-768 > 0
    # A forced even step gives a forbidden progression on the q
    # selected odd indices of E, hence 3q <= 2*256.
    v0 = max(v0, e-170)
    F = e+2*v0-512
    assert F > 46  # at least one odd member of P, not merely of K

    pool = IDPool()
    E = [pool.id(('E',i)) for i in range(M)]
    P = [pool.id(('P',i)) for i in range(M)]
    K = [pool.id(('K',i)) for i in range(257)]
    cnf = []
    def at(lits, b, lower):
        enc = CardEnc.atleast if lower else CardEnc.atmost
        cnf.extend(enc(lits=lits, bound=b, vpool=pool,
                       encoding=EncType.cardnetwrk).clauses)
    cnf.extend([[-E[0]], [P[1]]])
    for i in range(M):
        a,b,p = E[i],E[2*i%M],P[i]
        cnf.extend([[-a,-b,p],[-p,a],[-p,b],[-p,K[u(i)]]])
    for i in range(257):
        cnf.append([-K[i],P[i],P[-i%M]])
        if i%32 == 0:
            cnf.append([-K[i]])
        else:
            cnf.extend([[-K[i],-E[3*i%M]],[-K[i],-E[-3*i%M]]])
    ev = [K[i] for i in range(2,256,2) if i%32]
    od = K[1:256:2]
    at(E,e,True); at(E,e,False)
    at(E[::2],v0,True); at(E[::2],160,False)
    at(ev,23,False)
    at(ev,(2*e+v0-768+1)//2,True)
    at(od,(F+1)//2-23,True)
    at(ev+od,(F+1)//2,True)
    at(P,F,True)

    # B[r,t] means t is reachable with <=r summands of S.
    # Forward clauses suffice; residues and their negatives share a bit.
    inv3 = pow(3,-1,M)
    steps = [i for i in range(1,256) if i%32]
    prev = {t:K[u(inv3*t)] for t in steps}
    L1,L2 = (o+1)//2,2*o-M
    R = max((L1-1)//D,(L2-1)//D)
    for r in range(1,R+1):
        if r == 1:
            cur = prev
        else:
            cur = {t:pool.id(('ball',r,t)) for t in range(1,257)}
            for t,bt in prev.items():
                cnf.append([-bt,cur[t]])
                for s in steps:
                    if r==2 and s>t:
                        continue
                    bs = K[u(inv3*s)]
                    for w in {u(t+s),u(t-s)}-{0}:
                        cnf.append([-bt,-bs,cur[w]])
        for i in steps:
            for t,L in ((i,L1),(u(2*i),L2)):
                if r*D<L and t in cur:
                    cnf.append([-K[i],-cur[t]])
        prev = cur

    print(f'o={o} e={e} v>={v0} |P|>={F} odd_unsigned>={(F+1)//2-23} '
          f'D={D} radii={((L1-1)//D,(L2-1)//D)} clauses={len(cnf)}',
          flush=True)
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as sol:
        sol.conf_budget(1200)
        res=sol.solve_limited()
        if res is True:
            pos={x for x in sol.get_model() if x>0}
            ee={i for i in range(M) if E[i] in pos}
            pp={i for i in ee if 2*i%M in ee}
            kk=pp|{-i%M for i in pp}
            ss={0}|{3*i%M for i in kk}
            ball={0}
            assert len(ee)==e and not (ss&ee)
            for r in range(1,R+1):
                ball={(a+b)%M for a in ball for b in ss}
                if r*D<L1: assert not (ball&kk)
                if r*D<L2: assert not (ball&{2*i%M for i in kk})
            print('  RELAXATION SAT, not a cube certificate:',
                  'v=',sum(i%2==0 for i in ee),'|P|=',len(pp),'|K|=',len(kk),
                  'E_bitmask=',hex(sum(1<<i for i in ee)),flush=True)
        elif res is False:
            import gzip
            from pysat.formula import CNF
            raw=('\n'.join(sol.get_proof())+'\n').encode()
            base=f'forced512-o{o}'
            with gzip.open(base+'.drat.gz','wb') as f: f.write(raw)
            CNF(from_clauses=cnf).to_file(base+'.cnf')
            print('  UNSAT; DIMACS and gzipped DRAT:',base,
                  'proof SHA256:',sha256(raw).hexdigest(),flush=True)
        else:
            print('  UNKNOWN (conflict cutoff, not an exclusion)',
                  sol.accum_stats()['conflicts'],flush=True)
    print('  seconds',round(monotonic()-start,2),flush=True)

for o in range(328,320,-1):
    run(o)
```
