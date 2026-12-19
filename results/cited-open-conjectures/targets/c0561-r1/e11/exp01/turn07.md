```python
import numpy as np
from collections import Counter
from time import monotonic

# Exact deletion search: fix one off-layer orbit H and allow an arbitrary
# subfamily of a main layer k. At a node K is the largest still-allowed
# subset of that layer. Branch on deleting ALL providers of a missing
# trace, not on deleting individual members.
def experiment(m, seconds):
    start = monotonic()
    pw = [1]
    for _ in range(15):
        u = 2*pw[-1]
        pw.append(u ^ (19 if u & 16 else 0))
    assert pw[-1] == 1 and len(set(pw[:-1])) == 15
    lg = {a:i for i,a in enumerate(pw[:-1])}
    perms = np.array([[b if x == 0 else b ^ pw[(e+(1<<f)*lg[x])%15]
                       for x in range(16)] for f in range(4)
                      for e in range(15) for b in range(16)],dtype=np.int32)
    G = np.array([16*e+b for e in range(0,15,15//m) for b in range(16)])
    tab = []
    for off in (0,8):
        v = np.zeros((256,len(perms)),dtype=np.uint16)
        for t in range(1,256):
            v[t] = v[t&(t-1)] | (1 << perms[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def images(s,I):
        return tab[0][s&255,I] | tab[1][s>>8,I]
    oid=np.full(65536,-1,dtype=np.int32); reps=[]; weights=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(images(s,G))
            oid[o]=len(reps); reps.append(s); weights.append(len(o))
    ranks=[s.bit_count() for s in reps]
    def subs(s):
        a=[0]
        while s:
            b=s&-s; s-=b; a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def mask(it): return sum(1<<int(i) for i in it)
    def pack(a):
        return [int.from_bytes(row.tobytes(),'little') for row in
                np.packbits(a,axis=1,bitorder='little')]
    normal=[i for i,s in enumerate(reps) if int(images(s,slice(None)).min())==s]
    faces=[]
    for i,s in enumerate(reps):
        if ranks[i] not in (7,8): continue
        a,b=subs(s),subs(65535^s)
        hits=np.zeros((len(a),len(reps)),dtype=np.bool_)
        hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=True
        faces.append((i,hits))
    print('order',m,'normalizer representative pins',len(normal),flush=True)
    byrank=Counter(); nodes=0
    for k in (7,8):  # k=9 follows from k=7 by complementation.
        ids=[i for i,r in enumerate(ranks) if r==k]
        weightclasses=[(w,mask(j for j,i in enumerate(ids) if weights[i]==w))
                       for w in set(weights[i] for i in ids)]
        def mass(K):
            return sum(w*(K&b).bit_count() for w,b in weightclasses)
        FULL=(1<<len(ids))-1
        faceopts=[(i,h,pack(h[:,ids])) for i,h in faces]
        for hr in sorted(set(ranks)-{k},key=lambda r:(abs(r-k),r)):
            if k==8 and hr>8: continue
            complete=skipped=groupnodes=0
            for pin in (i for i in normal if ranks[i]==hr):
                s=reps[pin]; h=weights[pin]
                comparable=set(oid[subs(s)])|set(oid[s|subs(65535^s)])
                K0=FULL ^ mask(j for j,i in enumerate(ids) if i in comparable)
                if mass(K0)+h<=8008:
                    skipped+=1; continue
                # For k=7 only, a newly missing full trace on S can
                # be charged injectively to the deleted member S.
                options={7:[],8:[]}
                for i,hits,providers in faceopts:
                    r=ranks[i]
                    q=[(P&K0,j) for j,P in enumerate(providers) if not hits[j,pin]]
                    if any(P==0 for P,j in q): continue
                    anchor=r==7 and k==7 and not hits[-1,pin]
                    nonanchor=sorted({P for P,j in q if not(anchor and j==127)},
                                     key=int.bit_count)
                    minimal=[]
                    for P in nonanchor:
                        if not any((Z&P)==Z for Z in minimal): minimal.append(P)
                    own=(providers[-1]&K0) if anchor else 0
                    if anchor: assert own.bit_count()==1
                    options[r].append((weights[i],own,minimal))
                seen=set()
                def visit(K):
                    nonlocal nodes,groupnodes
                    if K in seen: return
                    seen.add(K); nodes+=1; groupnodes+=1
                    if nodes%64==0 and monotonic()-start>seconds: raise TimeoutError
                    W=mass(K)+h; budget=W-8009
                    if budget<0:return
                    # A surviving shattered eight-face has to be broken.
                    best=None
                    for _,_,Q in options[8]:
                        cuts={P&K for P in Q}
                        if 0 in cuts: continue
                        cuts={P for P in cuts if mass(P)<=budget}
                        if not cuts:return
                        if best is None or len(cuts)<len(best): best=cuts
                        if len(best)==1:break
                    if best is not None:
                        for P in best: visit(K&~P)
                        return
                    h7=0; thresholds=Counter(); branch=set()
                    for wf,own,Q in options[7]:
                        if own and not own&K: continue
                        cuts={P&K for P in Q}
                        if 0 in cuts:continue
                        h7+=wf
                        costs=[(mass(P),P) for P in cuts]
                        cheap=[(v,P) for v,P in costs if v<=budget]
                        if cheap:
                            thresholds[min(v for v,P in cheap)]+=wf
                            branch.update(P for v,P in cheap)
                    delta=10*(W-8008)-3*h7
                    if delta>0:
                        chosen=[reps[i] for j,i in enumerate(ids) if K>>j&1]+[s]
                        # Direct labeled verification, independent of branch bookkeeping.
                        F=np.unique(np.concatenate([images(t,G) for t in chosen]))
                        fam=set(F.tolist())
                        assert all(not any(u in fam for u in subs(int(t))[:-1]) for t in F)
                        H={r:sum(weights[i] for i in range(len(reps)) if ranks[i]==r
                                 and len(np.unique(F & reps[i]))==1<<r) for r in (7,8)}
                        assert (len(F),H[7],H[8])==(W,h7,0)
                        print('POSITIVE SECTION',m,k,hr,'size,h7,h8,Delta',W,h7,0,delta,
                              'orbit representatives',list(map(hex,chosen)),flush=True)
                        raise ArithmeticError
                    # After deleting d members, newly broken 7-faces
                    # either lose the anchor (at most d faces) or have
                    # non-anchor destruction cost <=d. Test every jump.
                    cum=0; possible=False
                    for d,v in sorted(thresholds.items()):
                        cum+=v
                        if delta-(7 if k==7 else 10)*d+3*cum>0:
                            possible=True; break
                    if not possible:return
                    # A loss of anchors alone cannot improve Delta.
                    # Superset cuts are redundant for this existence search.
                    minimal=[]
                    for P in sorted(branch,key=int.bit_count):
                        if not any((Z&P)==Z for Z in minimal): minimal.append(P)
                    for P in minimal:visit(K&~P)
                try:
                    visit(K0)
                except TimeoutError:
                    print('timeout at main/off rank',k,hr,'pin',hex(s),
                          'previous complete/nontrivial',complete,'trivial',skipped,
                          'nodes in current rank',groupnodes,flush=True)
                    return
                except ArithmeticError:
                    return
                complete+=1
            byrank[k,hr]=complete+skipped
            print('main/off rank',k,hr,'all pins certified nonpositive',
                  'nontrivial/trivial',complete,skipped,'nodes',groupnodes,flush=True)
    print('order',m,'ALL one-off-orbit cases complete',sum(byrank.values()),
          'nodes',nodes,'seconds',round(monotonic()-start,2),flush=True)
experiment(15,170)
experiment(5,72)
```
