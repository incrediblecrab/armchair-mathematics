```python
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from functools import lru_cache
from itertools import permutations
from time import monotonic
import re

A = "ABCDE"
K = ("AB", "AC", "BE", "CD", "DE")
N = {a: {a} for a in A}
for a, b in K:
    N[a].add(b)
    N[b].add(a)

def first_last_pass(p, q):
    # q reads the last occurrences from right to left.
    @lru_cache(None)
    def tail(i, j, side, last, C):
        best = 0 if last in C else -100
        seq = q if side else p
        for z in range(j if side else i, 5):
            if last and seq[z] not in N[last]:
                continue
            ii, jj = (i, z+1) if side else (z+1, j)
            if any(c in p[:ii-1] for c in C) or any(c in q[:jj-1] for c in C):
                # Empty prefixes must remain empty, not Python's [:-1].
                if ((ii and any(c in p[:ii-1] for c in C)) or
                    (jj and any(c in q[:jj-1] for c in C))):
                    continue
            loss = sum(x in C for x in p[i:ii]+q[j:jj])
            best = max(best, 1-loss+tail(ii, jj, 1-side, seq[z], C))
        return best
    return not any(tail(0, 0, 0, "", C) > 0 for C in K)

def merge(p, q):
    # Upper case = first occurrence, lower case = last occurrence.
    s = q[::-1]
    def rec(i, j, already):
        if i == j == 5:
            yield already
        if i < 5:
            yield from rec(i+1, j, already+p[i])
        if j < 5 and s[j] in p[:i]:
            yield from rec(i, j+1, already+s[j].lower())
    return rec(0, 0, "")

def score(w):
    R = [1]*len(w)
    best = 0
    for i in reversed(range(len(w))):
        L = 1
        for j in range(i+1,len(w)):
            if w[j] in N[w[i]]:
                L,R[j] = max(L,R[j]+1),max(R[j],L+1)
        best = max(best,L)
    return best

def plus(xs):
    xs = [str(x) for x in xs if str(x) != "0"]
    return "0" if not xs else xs[0] if len(xs)==1 else "(+ "+" ".join(xs)+")"

def experiment():
    lib = find_library("z3")
    if not lib:
        try:
            import z3
            import os
            lib = os.path.join(os.path.dirname(z3.__file__),"lib","libz3.so")
        except ImportError:
            print("No local Z3 library; symbolic search not run.")
            return
    z = CDLL(lib)
    def bind(name, args, ret):
        f = getattr(z,name)
        f.argtypes,f.restype = args,ret
        return f
    cfg = bind("Z3_mk_config",[],c_void_p)
    delcfg = bind("Z3_del_config",[c_void_p],None)
    mk = bind("Z3_mk_context",[c_void_p],c_void_p)
    drop = bind("Z3_del_context",[c_void_p],None)
    ev = bind("Z3_eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)

    perms = ["".join(p) for p in permutations(A)]
    orders = [(p,q) for p in perms if p[0]=="A" and p.index("B")<p.index("C")
              for q in perms if first_last_pass(p,q)]
    assert len(orders)==16, orders
    schemes = [(p,q,s) for p,q in orders for s in merge(p,q)]
    print("extreme permutations",len(orders),"joint first/last orders",len(schemes),flush=True)

    def test(s, deadline):
        config=cfg()
        ctx=mk(config)
        delcfg(config)
        def cmd(text):
            return ev(ctx,text.encode()).decode().strip()
        try:
            m=19
            cells = [{a:[] for a in A} for _ in range(m)]
            vs = []
            for h,ch in enumerate(s):
                cells[2*h][ch.upper()].append("1")
                if h==9:
                    break
                for a in A:
                    if a in s[:h+1] and a.lower() not in s[:h+1]:
                        v="v%d%s"%(h,a)
                        cells[2*h+1][a].append(v)
                        vs.append(v)
            @lru_cache(None)
            def expr(i,j,C):
                return plus(x for block in cells[i:j] for a in C for x in block[a])
            cmd("(set-option :timeout 1200)\n(set-logic QF_LIA)\n"
                +"(declare-const t Int)\n(assert (>= t 2))\n"
                +"\n".join("(declare-const %s Int)\n(assert (>= %s 0))"%(v,v) for v in vs)
                +"\n"+"\n".join("(assert (= %s t))"%expr(0,m,a) for a in A))
            rounds=0
            while monotonic()<deadline:
                status=cmd("(check-sat)")
                if status!="sat":
                    return status,rounds,None
                vals=dict((v,int(c)) for v,c in re.findall(
                    r"\((\w+)\s+(\d+)\)",cmd("(get-value (t "+" ".join(vs)+"))")))
                t=vals["t"]
                vals["1"]=1
                pref={a:[0] for a in A}
                blocks=[]
                for block in cells:
                    counts={a:sum(vals[x] for x in block[a]) for a in A}
                    blocks.append(counts)
                    for a in A:
                        pref[a].append(pref[a][-1]+counts[a])
                @lru_cache(None)
                def count(i,j,C):
                    return sum(pref[a][j]-pref[a][i] for a in C)
                @lru_cache(None)
                def tail(i,j,right,k):
                    # Only use known singleton landmarks, then append an
                    # entire incident blue clique in the remaining interval.
                    ans=max((count(i,j,C),0,i,j,C) for C in K if k in C)
                    if i==j:
                        return ans
                    h = j-1 if right else i
                    lo,hi = (i,j-1) if right else (i+1,j)
                    ans=max(ans,tail(lo,hi,right,k))
                    if h%2==0:
                        a=s[h//2].upper()
                        if a in N[k]:
                            v,b,l,r,C=tail(lo,hi,not right,a)
                            ans=max(ans,(v+1,b+1,l,r,C))
                    return ans

                violated={}
                for i in range(m+1):
                    for j in range(i,m+1):
                        for k in A:
                            neigh="".join(sorted(N[k]))
                            for odd in (0,1):
                                # Even: alternate prefix N[k], suffix k.
                                # Odd: alternate prefix k, suffix N[k].
                                L=k if odd else neigh
                                R=neigh if odd else k
                                a,b=count(0,i,L),count(j,m,R)
                                if odd and not a:
                                    continue
                                v,h,l,r,C=tail(i,j,bool(odd),k)
                                extra=2*min(a,b+odd)-odd+v-2*t
                                if extra<=0:
                                    continue
                                x,y=expr(0,i,L),expr(j,m,R)
                                # 2 min(x,y+odd)-odd+h+clique <= 2t.
                                # For an odd stub the prefix must be nonempty.
                                rhs="(- (* 2 t) %s)"%plus((h,expr(l,r,C)))
                                alts=["(<= (- (* 2 %s) %d) %s)"%(x,odd,rhs),
                                      "(<= (+ (* 2 %s) %d) %s)"%(y,odd,rhs)]
                                if odd:
                                    alts.append("(= %s 0)"%x)
                                cut="(assert (or "+" ".join(alts)+"))"
                                violated[cut]=extra
                tail.cache_clear()
                count.cache_clear()
                if not violated:
                    # An escaping histogram is not an avoiding word.
                    if t<=150:
                        w="".join(a*b[a] for b in blocks for a in A)
                        v=score(w)
                        if v==2*t:
                            print("VERIFIED WITNESS",t,w,v,flush=True)
                        sample=(t,v,w if t<=8 else None)
                    else:
                        sample=(t,None,None)
                    return "relaxation SAT",rounds,sample
                cuts=sorted(violated,key=violated.get,reverse=True)[:40]
                cmd("\n".join(cuts))
                rounds+=1
            return "time limit",rounds,None
        finally:
            drop(ctx)

    begin=monotonic()
    totals=Counter()
    profiles={o:Counter() for o in orders}
    escapes=[]
    # Interleave orders rather than exhausting a single permutation pair first.
    by_order={o:list(merge(*o)) for o in orders}
    for k in range(max(map(len,by_order.values()))):
        for o in orders:
            if k>=len(by_order[o]):
                continue
            if monotonic()-begin>263:
                print("TIME LIMIT",flush=True)
                break
            s=by_order[o][k]
            status,n,sample=test(s,min(begin+265,monotonic()+3.5))
            totals[status]+=1
            profiles[o][status]+=1
            if status=="relaxation SAT" and len(escapes)<8:
                escapes.append((s,n,sample))
        else:
            continue
        break
    print("unbounded multiplicity histogram relaxation",dict(totals),flush=True)
    for o in orders:
        print(o,len(by_order[o]),dict(profiles[o]))
    print("escaping orders, refinement rounds, (t, DP score of sorted gaps, word)",escapes)

experiment()
```
