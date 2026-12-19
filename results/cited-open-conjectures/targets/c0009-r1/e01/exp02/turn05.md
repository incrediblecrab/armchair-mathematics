```python
import multiprocessing as mp
import time
from functools import lru_cache
from pysat.card import CardEnc
from pysat.solvers import Solver

def solve(c, s, m, L, R, enlarged=False):
    # Encode the actual m+2 blocks, without merging middle blocks.
    n = L + m*s + R
    blocks = [0]*L + [h for h in range(1,m+1) for _ in range(s)] + [m+1]*R
    delta = m-1
    cnf, top = [], 0
    def var():
        nonlocal top
        top += 1
        return top
    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            cnf.append([x for x in xs if x is not False])
    def atmost(xs,k):
        nonlocal top
        k -= sum(x is True for x in xs)
        xs = [x for x in xs if type(x) is not bool]
        if k<0: cnf.append([])
        elif k<len(xs):
            enc = CardEnc.atmost(xs,bound=k,top_id=top)
            cnf.extend(enc.clauses)
            top = max(top,enc.nv)

    # Q encodes F=f on the left and G=g+1 on the right.
    Q = [[True]+[var() for _ in range(s)]+[False] for _ in range(L+R)]
    def ge(i,k): return Q[i][min(s+1,k)]
    for i,w in enumerate(Q):
        for x,y in zip(w,w[1:]): add(neg(y),x)
        if not enlarged: add(neg(w[s]) if i<L else w[1])
    if L==R:
        eq = True
        for i in range(L):
            for k in range(s,0,-1):
                x,y = ge(i,k),neg(ge(L+R-1-i,s+1-k))
                add(neg(eq),neg(x),y)
                z = var()
                add(neg(eq),x,y,z)
                add(neg(eq),neg(x),neg(y),z)
                eq = z
    closing = {}
    for i in range(L):
        for j in range(L,L+R):
            e = closing[i,j] = var()
            for u in range(s+1):
                add(-e,neg(ge(i,u)),ge(j,u+delta+1))
                add(e,ge(i,u+1),neg(ge(j,u+delta+1)))
    for k in range(s+1):
        atmost([ge(i,k) for i in range(L)], c-k)
        atmost([neg(ge(j,k+1)) for j in range(L,L+R)], c-(s-k))
        atmost([neg(ge(i,k+1)) for i in range(L)]+
               [ge(j,k+delta+1) for j in range(L,L+R)], c)

    def edge(i,j):
        a,b = blocks[i],blocks[j]
        if a==b: return True
        if a==0 and b==m+1: return closing[i,j-m*s]
        if b!=a+1: return False
        if a==0: return ge(i,(j-L)%s+1)
        if b==m+1: return neg(ge(j-m*s,(i-L)%s+1))
        return (i-L)%s >= (j-L)%s

    starts = [blocks.index(z) for z in range(m+2)]
    stops = starts[1:]+[n]
    @lru_cache(None)
    def path(i,j,d,k):
        if k>j-i+1: return False
        clique = j-max(i,starts[blocks[j]])+1 if d else min(j+1,stops[blocks[i]])-i
        if k<=clique: return True
        a = path(i+d,j-1+d,d,k)
        e = edge(i,j)
        if a is True or e is False: return a
        b = path(i+1-d,j-d,1-d,k-1)
        if b is False: return a
        if e is True and b is True: return True
        if a is False and e is True: return b
        if a is False and b is True: return e
        x = var()
        add(neg(a),x)
        add(neg(e),neg(b),x)
        add(-x,a,e)
        add(-x,a,b)
        return x
    for i in range(n):
        add(neg(path(i,n-1,0,c+1)))
        add(neg(path(0,i,1,c+1)))
    with Solver(name='cadical195',bootstrap_with=cnf) as so:
        if not so.solve(): return ('UNSAT',)
        model = set(so.get_model())
    ranks = [sum(x in model for x in w[1:-1]) for w in Q]
    f,g = ranks[:L],[x-1 for x in ranks[L:]]
    return ('SAT', f, g)

def verify(f,g,s,m,weak=False):
    vs = [(h,r) for h,w in enumerate([f]+[range(s)]*m+[g]) for r in w]
    n = len(vs)
    red = [[False]*n for _ in vs]
    for j,(b,y) in enumerate(vs):
        for i,(a,x) in enumerate(vs[:j]):
            if a==b: e=True
            elif (a,b)==(0,m+1): e=x+(0 if weak else m-1)<=y
            elif b!=a+1: e=False
            elif a==0 or b==m+1 or weak: e=x>y
            else: e=x>=y
            red[i][j]=e
    @lru_cache(None)
    def witness(i,j,d):
        if not red[i][j]: return ()
        if d: return (j,)+max([(i,)]+[witness(i,k,0) for k in range(i+1,j)],key=len)
        return (i,)+max([(j,)]+[witness(k,j,1) for k in range(i+1,j)],key=len)
    w=max((witness(i,j,d) for j in range(n) for i in range(j) for d in (0,1)),key=len)
    cycles=0
    for u in range(n):
        v=[int(i==u) for i in range(n)]
        for _ in range(m+1):
            v=[sum(v[i] for i in range(u,j) if not red[i][j]) for j in range(n)]
        cycles+=sum(v[j] for j in range(u+1,n) if not red[u][j])
    return n,len(w),cycles,w

ctx=mp.get_context('fork')
def worker(conn,args):
    conn.send(solve(*args))
    conn.close()
def run(args,secs):
    a,b=ctx.Pipe(False)
    p=ctx.Process(target=worker,args=(b,args))
    p.start()
    b.close()
    p.join(secs)
    if p.is_alive():
        p.terminate()
        p.join()
        ans=('TIME',)
    elif p.exitcode:
        raise RuntimeError((args,p.exitcode))
    else: ans=a.recv()
    a.close()
    return ans

start=time.monotonic()
# Find the largest attainable order, not just failure at the target.
for c,s,m in [(8,8,1),(13,12,3)]:
    target=c*(2*m+3)//2
    excluded=[]
    unresolved=[]
    found=False
    for N in range(target,m*s+c,-1):
        total=N-m*s
        for L in range(total//2,max(1,total-c)-1,-1):
            R=total-L
            args=(c,s,m,L,R,False)
            ans=run(args,12)
            if ans[0]=='UNSAT':
                excluded.append((N,L,R))
            elif ans[0]=='TIME':
                unresolved.append((N,L,R))
            else:
                f,g=ans[1:]
                cert=verify(f,g,s,m)
                assert cert[:3]==(N,c,0) or (cert[0]==N and cert[1]<c and cert[2]==0)
                print("attained (c,s,m,L,R)",args[:5],"f,g",f,g,
                      "(N,max red,blue cycles,witness)",cert,flush=True)
                if m==1:
                    for copies in (2,3,4):
                        ext=verify(f,g,s,copies,weak=True)
                        print("same weak words, b =",copies+2,"(N,max red,blue cycles)",ext[:3],flush=True)
                        assert ext[1]<=c and ext[2]==0
                found=True
                break
        if found: break
    print("excluded (N,L,R):",excluded,"unresolved:",unresolved,flush=True)

# Finish the first unresolved layers of the enlarged weak class from turn 4.
for args0 in [(16,14,13,13),(17,13,14,15),(17,14,14,14),
              (17,15,13,14),(17,16,13,13),(18,15,14,16),(18,15,15,15),
              (18,16,14,15),(18,17,13,15),(18,17,14,14)]:
    secs=min(40,275-(time.monotonic()-start))
    if secs<2: break
    c,s,L,R=args0
    ans=run((c,s,1,L,R,True),secs)
    print("enlarged (c,h,L,R)",args0,ans,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ans[0]=='SAT':
        cert=verify(ans[1],ans[2],s,1)
        print("candidate (N,max red,blue triangles,witness)",cert,flush=True)
        assert cert[0]==5*c//2 and cert[1]<=c and cert[2]==0
        break
```
