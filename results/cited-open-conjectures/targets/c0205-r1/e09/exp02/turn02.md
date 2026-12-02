```python
from pathlib import Path
import sys, json, hashlib, time
from collections import Counter
work = Path("/home/runner/work/_temp/w/rooted314_o2xk55u4")
sys.path.insert(0,str(work))
import rootsearch as z

src = r'''
from rootsearch import *
from itertools import product
from time import monotonic

def guest_cut(pool, F, candidates):
    # One additional sole crossing, with the arc chosen by an assumption.
    L=[pool.id() for _ in V]
    R=[pool.id() for _ in V]
    S=[pool.id() for _ in V]
    for i in V:
        F.extend([[L[i],R[i],S[i]],[-L[i],-R[i]],[-L[i],-S[i]],[-R[i],-S[i]]])
    F.extend(CardEnc.equals(S,2,vpool=pool).clauses)
    allow={e:pool.id() for e in candidates}
    F.extend(CardEnc.atmost(list(allow.values()),1,vpool=pool).clauses)
    for (i,j),a in allow.items():
        F.extend([[-a,L[i]],[-a,R[j]],[-a,arc(i,j)]])
    for i,j in product(V,V):
        if i!=j:
            F.append([-L[i],-R[j],-arc(i,j)]+([allow[i,j]] if (i,j) in allow else []))
    return allow

def preliminary(k,r):
    rep=r["rep"]
    u,v,l,s=rep
    cc=[(i,j) for i in Y for j in X if j!=v and (not (l>>i&1) or (s>>j&1))]
    F,pool=base(v)
    F.extend([a] for a in assume(rep))
    allow=guest_cut(pool,F,cc)
    good={}
    best=r["A"]
    score=r["other"]
    tested=0
    with Solver(name='cadical195',bootstrap_with=F) as sol:
        for i,j in cc:
            e=i,j
            if e in good: continue
            tested+=1
            A,_=solve_connected(sol,[allow[e]])
            if A is not None:
                cert=critical(A)
                assert e in cert and (u,v) in cert
                for d in cert:
                    if d!=(u,v): good[d]=True
                if len(cert)-1>score: best,score=A,len(cert)-1
    # Upper bound in a *single* strong adjacency, permitting the cuts for
    # the supported arcs themselves to have come from different adjacencies.
    E=sorted(good)
    hi=min(10,len(E))
    while hi>score:
        F,pool=base(v)
        F.extend([a] for a in assume(rep))
        F.extend(CardEnc.atleast([arc(*e) for e in E],hi,vpool=pool).clauses)
        with Solver(name='cadical195',bootstrap_with=F) as sol:
            A,_=solve_connected(sol,[])
        if A is not None:
            cert=critical(A)
            if len(cert)-1>score: best,score=A,len(cert)-1
            break
        hi-=1
    return dict(k=k,possible=E,lo=score,hi=hi,A=best,tested=tested)

def main():
    roots=json.loads((HERE/'roots.json').read_text())
    out=HERE/'guest.jsonl'
    old=[json.loads(line) for line in out.read_text().splitlines()] if out.exists() else []
    done={d['k'] for d in old}
    start=monotonic()
    with out.open('a') as f:
        for k,r in enumerate(roots):
            if k in done or r["A"] is None: continue
            d=preliminary(k,r)
            f.write(json.dumps(d,separators=(',',':'))+'\n')
            f.flush()
            old.append(d)
            if len(old)%10==0: print('finished',len(old),'in',round(monotonic()-start,1),'sec',flush=True)
            if monotonic()-start>235: break
    for j in range(3):
        part=[d for d in old if (roots[d['k']]['rep'][3]&63).bit_count()==j]
        print('S_X',j,'completed',len(part),'(achieved,upper):',sorted(Counter((d['lo'],d['hi']) for d in part).items()))
    print('still permitting 10 other critical arcs:',[d['k'] for d in old if d['hi']==10])
    print('best confirmed:',max(old,key=lambda d:d['lo'],default=None))
    print('guest-support digest',hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__': main()
'''
p=work/'guest.py'
p.write_text(src)
exec(compile(src,str(p),'exec'),{'__file__':str(p),'__name__':'__main__'})
```
