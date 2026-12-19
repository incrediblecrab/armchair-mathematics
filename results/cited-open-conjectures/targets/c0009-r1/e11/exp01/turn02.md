```python
from pathlib import Path
import sys
work = Path("p7c5_rect_u7ut83tr").resolve()
sys.path.insert(0,str(work))
import rect

src = r'''
import rect
from itertools import combinations

def build(n=27):
    nv,base,e,H = rect.build(n)
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*cl): base.append(list(cl))
    def disj(xs):
        t=var()
        for x in xs: add(-x,t)
        add(-t,*xs)
        return t
    def conj(x,y):
        t=var()
        add(-t,x); add(-t,y); add(-x,-y,t)
        return t

    # A[k,v], Z[k,v]: an increasing k-edge blue path ends/starts at v.
    A={}; Z={}
    for k in (1,2,3):
        for v in range(n):
            A[k,v]=disj([H[k,i,v] for i in range(v-k+1)])
            Z[k,v]=disj([H[k,v,j] for j in range(v+k,n)])
    for k in (2,3,4,5):
        for v in range(n):
            for T,others in ((A,range(v)),(Z,range(v+1,n))):
                ws=[conj(T[k-1,u],e[min(u,v),max(u,v)]) for u in others]
                if k<=3:
                    t=T[k,v]
                    for w in ws: add(-w,t)
                    add(-t,*ws)
                else:
                    T[k,v]=disj(ws)
                add(-T[k,v],T[k-1,v])

    # The vertices of any one exact longest-path rank are a red clique.
    # This applies to ranks measured in either direction, without a height cap.
    from pysat.card import CardEnc,EncType
    for T in (A,Z):
        for k in range(5):
            xs=[conj(T[k,v],-T[k+1,v]) if k else -T[1,v] for v in range(n)]
            f=CardEnc.atmost(xs,bound=6,top_id=nv,encoding=EncType.seqcounter)
            nv=f.nv
            base.extend(f.clauses)
    return (nv,base,e,H),A,Z

def canonical(data,A,Z,c,n=27):
    nv,base,e,H=data
    f=list(base)
    # Choose the least possible third vertex over all six-paths in both
    # directions. This partitions colorings up to reflection, not paths.
    for t in range(2,c):
        f.extend([[-A[2,t],-Z[3,t]],[-Z[2,n-1-t],-A[3,n-1-t]]])
    f.extend([[A[2,c]],[Z[3,c]]])
    # In a witnessing path, fourth vertex d has n-1-d >= c.
    ws=[]
    for d in range(c+1,n-c):
        nv+=1
        ws.append(nv)
        f.extend([[-nv,e[c,d]],[-nv,Z[2,d]],[-e[c,d],-Z[2,d],nv]])
    f.append(ws)
    return nv,f,e,H

def run(args,c,seconds):
    from pathlib import Path
    from threading import Timer
    from pysat.solvers import Solver
    import gzip,time
    data,A,Z=args
    nv,f,e,H=canonical(data,A,Z,c)
    stem=rect.HOME/f'canon{c}'
    t=time.monotonic()
    with Solver(name='g4',bootstrap_with=f,with_proof=True) as sl:
        tm=Timer(seconds,sl.interrupt)
        tm.start()
        try: ans=sl.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join(); sl.clear_interrupt()
        print('canonical',c,ans,'conflicts',sl.accum_stats()['conflicts'],
              'sec',round(time.monotonic()-t,2),flush=True)
        if ans is True:
            cnt,bits=rect.recount(e,sl.get_model())
            print('SAT counts',cnt,'bits',bits,flush=True)
            assert cnt==[0,0,0]
            stem.with_suffix('.witness').write_text(bits+'\n')
        elif ans is False:
            rows=sl.get_proof() or []
            if not rows or rows[-1].strip()!='0': rows.append('0')
            with gzip.open(stem.with_suffix('.gz'),'wt',compresslevel=1) as out:
                out.writelines(row+'\n' for row in rows)
            print('saved',stem.name,len(rows),'CNF',rect.digest(f),flush=True)
    return ans

def check(args,c):
    import gzip,hashlib,time
    from pysat.solvers import Solver
    nv,f,_,_=canonical(*args,c)
    sha=hashlib.sha256(); cnt=0
    with Solver(name='m22',bootstrap_with=f) as ck,gzip.open(rect.HOME/f'canon{c}.gz','rb') as pf:
        for line in pf:
            sha.update(line)
            if line.startswith(b'd'): continue
            row=list(map(int,line.split()))
            assert row[-1]==0 and 0 not in row[:-1]
            cl=row[:-1]
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(c,cnt,cl)
            cnt+=1
            if not cl: break
            ck.add_clause(cl)
        else: raise ValueError('missing empty clause')
    print('CHECKED canonical',c,'RUP',cnt,'sha256',sha.hexdigest(),flush=True)
    (rect.HOME/f'canon{c}.ok').write_text(f'{cnt} {sha.hexdigest()}\n')
'''
(work/"canon.py").write_text(src)
import canon
args=canon.build()
for c in (12,11,4,10,5,9,6,8,7):
    status=canon.run(args,c,16)
    if status is False: canon.check(args,c)
    if status is True: break
```
