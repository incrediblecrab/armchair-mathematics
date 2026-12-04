```python
import ctypes as ct
from ctypes.util import find_library
from itertools import combinations
from time import monotonic

z = ct.CDLL(find_library("z3"))
P = ct.c_void_p
def bind(name, result, *args):
    f = getattr(z, name)
    f.restype, f.argtypes = result, list(args)
    return f
mkcfg = bind("Z3_mk_config", P)
mkctx = bind("Z3_mk_context", P, P)
delcfg = bind("Z3_del_config", None, P)
delctx = bind("Z3_del_context", None, P)
evaluate = bind("Z3_eval_smtlib2_string", ct.c_char_p, P, ct.c_char_p)

def probe(layout, tmin, fixed, seconds):
    start = monotonic()
    core = (0,1,3,4,6)
    Cs = [tuple((a+j)%8 for j in range(3)) for a in range(8)]
    Cs = [C for C in Cs if len(set(C).intersection(core))==2]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    def op(name, *args):
        return '('+name+' '+' '.join(map(str,args))+')'
    def con(*args): return op('and',*args) if len(args)>1 else args[0]
    def dis(*args): return op('or',*args) if len(args)>1 else args[0]
    def plus(*args): return op('+',*args)
    txt = [f'(set-option :timeout {int(seconds*1000)})',
           '(set-logic QF_LIA)', '(declare-const t Int)',
           '(define-fun q () Int (+ (* 2 t) 1))']
    def decl(name,typ='Int'):
        txt.append(f'(declare-const {name} {typ})')
        return name
    def define(name, expr, typ='Int'):
        txt.append(f'(define-fun {name} () {typ} {expr})')
        return name
    def must(expr): txt.append('(assert '+expr+')')
    must(op('=', 't', fixed) if fixed is not None else op('>=','t',tmin))
    mid=decl('mid')
    must(con(op('<=',op('*',2,mid),'t'),op('<=','t',plus(op('*',2,mid),1))))
    J=[[] for _ in range(8)]
    letters=[]
    F=[]
    for c in range(8):
        if c not in core:
            offsets=[0]
        elif layout=='extreme':
            offsets=[0,'(- t 1)']
        elif layout=='guard':
            offsets=[0,1,'(- t 2)','(- t 1)']
        else:
            offsets=[0,'mid','(- t 1)']
        for k,r in enumerate(offsets):
            x=len(letters)
            letters.append(c)
            J[c].append(x)
            row=[]
            for b in range(8):
                if b==c: row.append(str(r)); continue
                u=decl(f'p{x}_{b}')
                must(con(op('<=',0,u),op('<=',u,'t' if b in core else 1)))
                row.append(u)
            F.append(row)
    n=len(letters)
    lt={}
    for x,y in combinations(range(n),2):
        a,b=letters[x],letters[y]
        u=decl(f'lt{x}_{y}','Bool') if a!=b else 'true'
        lt[x,y],lt[y,x]=u,op('not',u)
        for i,j,lit in ((x,y,u),(y,x,lt[y,x])):
            if lit=='(not true)': continue
            must(op('=>',lit,con(*(op('<' if c==letters[i] else '<=',F[i][c],F[j][c])
                                   for c in range(8)))))
    must(lt[J[5][0],J[7][0]])
    # Rank vectors alone enforce a common total order: their coordinate
    # sums are strictly increasing in every asserted comparison.
    f=[[define(f'r{i}_{x}',plus(*(F[x][a] for a in C))) for x in range(n)]
       for i,C in enumerate(Cs)]
    for i,C in enumerate(Cs):
        for x,a in enumerate(letters):
            if a in C: continue
            opts=[]
            for b in C:
                if blue(a,b): continue
                vals=[define(f's{i}_{x}_{y}',plus(f[i][x],f[i][y],op('ite',lt[x,y],1,0)))
                      for y in J[b]]
                opts.extend(con(op('<=','q',v),op('<=',v,'(+ q 1)')) for v in vals)
                # Omitted copies of b must lie strictly between successive
                # landmarks. Their rank sums are strictly between the two
                # displayed values; permit the missing red neighbour there.
                for j,(l,r) in enumerate(zip(J[b],J[b][1:])):
                    opts.append(con(op('<',plus(F[l][b],1),F[r][b]),
                                    op('<=',vals[j],'q'),op('>',vals[j+1],'q')))
            must(dis(*opts))
    for i,C in enumerate(Cs):
        for j,D in enumerate(Cs):
            U=[define(f'u{i}_{j}_{x}',op('-',op('*',2,f[i][x]),f[j][x]))
               for x in range(n)]
            for x,a in enumerate(letters):
                for y,b in enumerate(letters):
                    if x==y or not blue(a,b): continue
                    X,Y=int(a in D),int(b in C)
                    for side in (0,1):
                        first,last=(b,a) if side else (a,b)
                        if first not in C or last not in D: continue
                        # Outside C supplies a prefix of 2h+side vertices,
                        # with h <= f_C(x)+1-side and
                        # h <= q-f_C(y)-[y in C]+1. Append all interior D.
                        # For an odd prefix h must also be >=1.
                        neutral=[]
                        if side: neutral=[op('>=',f[i][x],1)]
                        bad=con(lt[x,y],*neutral,
                                op('>=',plus(U[x],f[j][y]),plus('q',-1+side+X)),
                                op('<=',plus(U[y],f[j][x]),plus('q',1-2*Y+side-X)))
                        must(op('not',bad))
    cfg=mkcfg()
    ctx=mkctx(cfg)
    delcfg(cfg)
    try:
        res=evaluate(ctx,('\n'.join(txt)+'\n(check-sat)').encode()).decode().strip()
        print(layout,'t='+str(fixed) if fixed else 't>='+str(tmin),res,
              'seconds',round(monotonic()-start,1),flush=True)
        if res=='sat':
            import re
            queries=['t']+[v for row in F for v in row if v.startswith('p')]
            ans=evaluate(ctx,('(get-value ('+' '.join(queries)+'))').encode()).decode()
            model={k:int(v) for k,v in re.findall(r'\((t|p\d+_\d+)\s+(\d+)\)',ans)}
            t=model['t']
            def val(v):
                if v=='mid': return t//2
                if v.startswith('(- t'): return t-int(v[5:-1])
                return model[v] if v.startswith('p') else int(v)
            rows=[[val(v) for v in row] for row in F]
            order=sorted(range(n),key=lambda x:sum(rows[x]))
            used=[0]*8
            w=[]
            for x in order:
                for a in range(8):
                    assert rows[x][a]>=used[a]
                    w.extend([a]*(rows[x][a]-used[a]))
                used=rows[x].copy()
                w.append(letters[x])
                used[letters[x]]+=1
            for a in range(8): w.extend([a]*((t if a in core else 1)-used[a]))
            if t<=150:
                N=len(w)
                R=[1]*N
                best=1
                for x in range(N-2,-1,-1):
                    l=1
                    for y in range(x+1,N):
                        old=l
                        if blue(w[x],w[y]):
                            l=max(l,R[y]+1)
                            R[y]=max(R[y],old+1)
                    best=max(best,l)
                print('realized t',t,'canonical completion maximum',best,
                      'word',''.join(map(str,w)) if best<=2*t+1 else '(not a witness)',flush=True)
    finally:
        delctx(ctx)

for cfg in [('extreme',0,3,12),('extreme',0,8,18),('extreme',13,None,42),
            ('median',13,None,52),('guard',13,None,70),('median',0,13,38)]:
    probe(*cfg)
```
