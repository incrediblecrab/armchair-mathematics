```python
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from hashlib import sha256
import json, shutil, subprocess
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Everything needed for this run is regenerated; no earlier /tmp paths are used.
start = monotonic()
V = tuple(range(13))
ALL = (1 << 13) - 1
deletions = [(s, sum(1 << i for i in s))
             for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 92

def patterns():
    ans = []
    for x,y,z,t in [(5,8,0,3),(6,7,0,3),(6,7,0,4),(6,6,1,2)]:
        m = 3-z
        matching = {(i,i) for i in range(m)}
        extra = sorted({(i,j) for i in range(x) for j in range(y)}-matching)
        keys = set()
        for other in combinations(extra,t-m):
            e = matching.union(other)
            cols = sorted({j for i,j in e})
            keys.add(min(tuple(sorted((sum(1 << p[cols.index(j)]
                         for a,j in e if a==i) for i in range(x)),reverse=True))
                         for p in permutations(range(len(cols)))))
        for key in sorted(keys):
            ans.append((x,y,z,t,tuple((i,x+j) for i,b in enumerate(key)
                                      for j in range(y) if b>>j&1)))
    return ans

def formula(pat):
    x,y,z,t,P = pat
    X,Y = tuple(range(x)),tuple(range(x,x+y))
    O,I = tuple(i for i in V if i not in X),tuple(i for i in V if i not in Y)
    ncopy = len(O)+len(I)
    hmax = ncopy-(ncopy+6)//7
    hmin = max(x,y)+4*z+t
    vp,F = IDPool(),[]
    A = {(i,j):vp.id() for i in V for j in V if i!=j}
    E = tuple((u,v) for u in O for v in I if u!=v)
    H = [A[e] for e in E]
    def upper(lits,k,guard=()):
        if k>=len(lits): return
        if k<0:
            F.append(list(guard))
            return
        if k==0:
            F.extend([*guard,-p] for p in lits)
            return
        c = CardEnc.atmost(lits=list(lits),bound=k,vpool=vp,
                           encoding=EncType.seqcounter).clauses
        F.extend([*guard,*a] for a in c)
    def lower(lits,k,guard=()):
        upper([-p for p in lits],len(lits)-k,guard)
    lower(H,hmin)
    upper(H,hmax)
    top = vp.id()
    if hmax==hmin: F.append([top])
    else:
        assert hmax==hmin+1
        lower(H,hmax,[-top])
        upper(H,hmin,[top])
    for i in X:
        for j in Y:
            F.append([A[i,j] if (i,j) in P else -A[i,j]])
    for i in V:
        for out,low,sur in ((1,i in X,hmax-y-4*z-t),
                            (0,i in Y,hmax-x-4*z-t)):
            d = [A[i,j] if out else A[j,i] for j in V if i!=j]
            lower(d,3 if low else 4)
            upper(d,3 if low else 4+sur)
    by = {(side,v):[e for e in E if e[side]==v]
          for side,vs in enumerate((O,I)) for v in vs}
    # With h=hmax there are two trees, no isolates. For 13 copies
    # their edge counts are 6+5, for 14 copies 6+6. This follows
    # from 9m <= 8(m+1)-leaves, hence m<=6 in each tree.
    ds = {}
    for key,es in by.items():
        side,v = key
        inc = [A[e] for e in es]
        upper(inc,4)
        lower(inc,1,[-top])
        upper(inc,2 if ncopy==14 else 3,[-top])
        if (x,y)==(5,8):
            (upper if side==0 else lower)(inc,2)
        two,three = vp.id(),vp.id()
        for flag,k in [(two,2),(three,3)]:
            lower(inc,k,[-flag])
            upper(inc,k-1,[flag])
        ds[key] = two,three
    for u,w in combinations(O,2):
        for a,b in combinations(I,2):
            q = [(u,a),(w,a),(u,b),(w,b)]
            if all(e in A for e in q): F.append([-A[e] for e in q])

    order = E+tuple(e for e in A if e not in E)
    def leader(swaps):
        perm = list(V)
        for a,b in swaps: perm[a],perm[b] = perm[b],perm[a]
        assert {(perm[i],perm[j]) for i,j in P} == set(P)
        guard,seen = [],set()
        for i,j in order:
            a,b = A[i,j],A[perm[i],perm[j]]
            if a==b or (b,a) in seen: continue
            seen.add((a,b))
            nxt = vp.id()
            F.extend([guard+[a,-b],guard+[a,nxt],guard+[-b,nxt]])
            guard = [-nxt]
    for side in (X,Y):
        groups = {}
        for v in side:
            sig = tuple(j for i,j in P if i==v) if side==X else tuple(i for i,j in P if j==v)
            groups.setdefault(sig,[]).append(v)
        for g in groups.values():
            for a,b in zip(g,g[1:]): leader([(a,b)])
    solo = [(i,j) for i,j in P if sum(a==i for a,b in P)==sum(b==j for a,b in P)==1]
    for (a,b),(c,d) in zip(solo,solo[1:]): leader([(a,c),(b,d)])

    L,R,Q = {},{},{}
    for e in E:
        u,v = e
        av = A[e]
        W = [w for w in V if w not in e]
        l,r,s = ({w:vp.id() for w in W} for _ in range(3))
        for w in W:
            a,b,c = l[w],r[w],s[w]
            F.extend([[-av,a,b,c],[-a,-b],[-a,-c],[-b,-c],[-a,av],[-b,av],[-c,av]])
        upper(list(s.values()),2)
        for w in W: F.append([-av]+[s[p] for p in W if p!=w])
        L[e],R[e] = dict(l),dict(r)
        L[e][u] = R[e][v] = av
        for p,a in L[e].items():
            for q,b in R[e].items():
                if p!=q and (p,q)!=e: F.append([-a,-b,-A[p,q]])
        for side,vs in [(0,r),(1,l)]:
            with ITotalizer(lits=list(vs.values()),ubound=7,top_id=vp.top) as tot:
                vp.top = tot.top_id
                F.extend(tot.cnf.clauses)
                bits = list(tot.rhs)
            F.append([-bits[7]])
            for b in bits[:7]: F.append([-b,av])
            for b in bits[:2]: F.append([-av,b])
            Q[side,e] = [None]+bits[:7]
        # The two charges sum to exactly 9; these are complementary thresholds.
        for j in range(3,8):
            a,b = Q[0,e][j],Q[1,e][10-j]
            F.extend([[-av,a,b],[-a,-b]])
        # If the tail-side fragment has three vertices, a high-outdegree
        # companion must use all four possible targets, including u.
        # The reverse implication on a three-vertex head side is dual.
        for w in W:
            if w in O: F.append([Q[1,e][3],-l[w],A[w,u]])
            if w in I: F.append([Q[0,e][3],-r[w],A[v,w]])

    for (side,v),es in by.items():
        for w in V:
            vals = [(R if side==0 else L)[e].get(w) for e in es]
            for a,b in combinations([p for p in vals if p],2): F.append([-a,-b])
        charges = [p for e in es for p in Q[side,e][1:]]
        deg = [A[v,j] if side==0 else A[j,v] for j in V if j!=v]
        upper(charges,8)
        upper(charges+deg,12)
        two,three = ds[side,v]
        # At hmax, sum of (8 - incident load) is 5 or 4.
        # There are at least four leaves, each using up one unit of
        # deficit. Thus a leaf has load >=6 (>=7 on 14 copies);
        # a nonleaf has load >=7 (>=8 on 14 copies).
        leafmin = 6+(ncopy==14)
        for e in es: F.append([-top,two,-A[e],Q[side,e][leafmin]])
        for e,f in combinations(es,2):
            a,b = Q[side,e],Q[side,f]
            for j in range(2,8):
                if 2<=9-j<=7: F.append([-a[j],-b[9-j]])
            for j in range(2,8):
                k = leafmin+2-j
                if 2<=k<=7:
                    F.append([-top,three,-A[e],-A[f],a[j],b[k]])
    return F,A,E,vp.top

# Independent DRUP checker: two watched literals; only original clauses
# and already-verified additions are used. Ignoring deletions is sound.
native = r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Check {
  vector<vector<int>> c,watch;
  vector<signed char> val;
  vector<int> tr;
  size_t head=0;
  bool dead=false;
  Check(int n):watch(2*n+2),val(n+1){}
  int ix(int p){return 2*abs(p)+(p<0);}
  int value(int p){return val.at(abs(p))*(p<0?-1:1);}
  bool put(int p){
    int t=value(p); if(t) return t>0;
    tr.push_back(p); val[abs(p)]=(p<0?-1:1); return true;
  }
  bool prop(){
    while(head<tr.size()){
      int f=-tr[head++]; auto &w=watch[ix(f)];
      for(size_t i=0;i<w.size();){
        int id=w[i]; auto &a=c[id];
        if(a[0]==f) swap(a[0],a[1]);
        if(a[1]!=f) abort();
        if(value(a[0])>0){++i;continue;}
        size_t k=2; while(k<a.size() && value(a[k])<0) ++k;
        if(k<a.size()){
          swap(a[1],a[k]); watch[ix(a[1])].push_back(id);
          w[i]=w.back(); w.pop_back();
        }else{
          if(!put(a[0])) return false;
          ++i;
        }
      }
    }
    return true;
  }
  void add(vector<int> a){
    if(dead) return;
    sort(a.begin(),a.end()); a.erase(unique(a.begin(),a.end()),a.end());
    vector<int>b; for(int p:a){
      if(value(p)>0 || binary_search(a.begin(),a.end(),-p)) return;
      if(!value(p)) b.push_back(p);
    }
    if(b.empty()){dead=true;return;}
    if(b.size()==1){dead=!put(b[0])||!prop();return;}
    int id=c.size(); c.push_back(b);
    watch[ix(b[0])].push_back(id); watch[ix(b[1])].push_back(id);
  }
  bool rup(const vector<int>& a){
    if(dead) return true;
    size_t base=tr.size();
    bool ok=true;
    for(int p:a) if(!put(-p)){ok=false;break;}
    if(ok) ok=prop();
    while(tr.size()>base){val[abs(tr.back())]=0;tr.pop_back();}
    head=base;
    return !ok;
  }
};
int main(int argc,char**argv){
  ifstream f(argv[1]),p(argv[2]); string h,cn; int n,m;
  if(!(f>>h>>cn>>n>>m)||h!="p"||cn!="cnf") return 2;
  Check ck(n); int x; vector<int>a;
  for(int j=0;j<m;++j){a.clear();while(f>>x && x) a.push_back(x);if(!f)return 3;ck.add(a);}
  string line; int count=0;
  while(getline(p,line)){
    if(line.empty()||line[0]=='d')continue;
    istringstream s(line);a.clear();while(s>>x && x)a.push_back(x);
    if(!s || !ck.rup(a)){cerr<<"non-RUP addition "<<count+1;return 4;}
    ++count;
    if(a.empty()){cout<<"CHECKED UNSAT; RUP additions through empty="<<count;return 0;}
    ck.add(a);
  }
  return 5;
}
'''

def reach(rows,live,start):
    got = todo = 1<<start
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & live & ~got
        todo |= add
        got |= add
    return got

def solve(idx,pat,wd,checker,seconds):
    x,y,z,t,P = pat
    F,A,E,nv = formula(pat)
    stem = wd/f"p{idx}"
    print(f"P{idx} {(x,y,z,t)} localXY={[(i,j-x) for i,j in P]} "
          f"vars={nv} clauses={len(F)}",flush=True)
    satend = min(start+273,monotonic()+seconds)
    ncuts = 0
    with Glucose4(bootstrap_with=F,with_proof=True) as sat:
        while monotonic()<satend:
            timer = Timer(max(.001,satend-monotonic()),sat.interrupt)
            timer.start()
            try: status = sat.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            if status is None: break
            if not status:
                trace = sat.get_proof() or []
                if not trace or trace[-1].strip()!="0": trace.append("0")
                proof = ("\n".join(trace)+"\n").encode()
                dimacs = (f"p cnf {nv} {len(F)}\n"+"".join(
                    " ".join(map(str,c))+" 0\n" for c in F)).encode()
                fp,fc = stem.with_suffix(".drup"),stem.with_suffix(".cnf")
                fp.write_bytes(proof)
                fc.write_bytes(dimacs)
                remain = min(42,start+286-monotonic())
                verdict = "CHECK TIMEOUT"
                if remain>0 and checker:
                    try:
                        cp = subprocess.run([str(checker),str(fc),str(fp)],
                                            capture_output=True,text=True,timeout=remain)
                        verdict = cp.stdout if cp.returncode==0 else f"CHECK FAILED {cp.returncode} {cp.stderr}"
                    except subprocess.TimeoutExpired: pass
                elif remain>0:
                    until = monotonic()+remain
                    with Minisat22(bootstrap_with=F) as ck:
                        for j,line in enumerate(trace):
                            if j%128==0 and monotonic()>until: break
                            if line.startswith("d "): continue
                            c = list(map(int,line.split()))
                            assert c.pop()==0
                            ok,_ = ck.propagate(assumptions=[-p for p in c])
                            if ok:
                                verdict=f"NON-RUP {j}"
                                break
                            if not c:
                                verdict=f"CHECKED UNSAT; trace lines through empty={j+1}"
                                break
                            ck.add_clause(c)
                print(f"P{idx} {verdict}; cuts={ncuts}; bytes={len(proof)}; "
                      f"cnf_sha256={sha256(dimacs).hexdigest()}; "
                      f"proof_sha256={sha256(proof).hexdigest()}",flush=True)
                return
            model = {p for p in sat.get_model() if p>0}
            rows,back = [0]*13,[0]*13
            for (i,j),a in A.items():
                if a in model:
                    rows[i] |= 1<<j
                    back[j] |= 1<<i
            checks,bad = [],set()
            for S,sm in deletions:
                live = ALL^sm
                q = (live & -live).bit_length()-1
                f,b = reach(rows,live,q),reach(back,live,q)
                checks.append((S,f,b))
                if f!=live: bad.add((f,live^f))
                if b!=live: bad.add((live^b,b))
            if bad:
                for l,r in sorted(bad):
                    c = [a for (i,j),a in A.items() if l>>i&1 and r>>j&1]
                    assert c and model.isdisjoint(c)
                    sat.add_clause(c)
                    F.append(c)
                    ncuts += 1
                continue
            deg = [(back[i].bit_count(),rows[i].bit_count()) for i in V]
            assert all(min(p)>=3 and p!=(3,3) for p in deg)
            assert all((o==3)==(i<x) and (d==3)==(x<=i<x+y)
                       for i,(d,o) in enumerate(deg))
            assert {(i,j) for i in range(x) for j in range(x,x+y) if rows[i]>>j&1}==set(P)
            cert = []
            for u,v in E:
                if not rows[u]>>v&1: continue
                rr=rows.copy()
                rr[u]^=1<<v
                for S,sm in deletions:
                    if len(S)!=2 or u in S or v in S: continue
                    live=ALL^sm
                    l=reach(rr,live,u)
                    if l>>v&1: continue
                    r=live^l
                    assert [(i,j) for i in V if l>>i&1 for j in V
                            if r>>j&1 and rows[i]>>j&1]==[(u,v)]
                    cert.append((u,v,l,sm,r))
                    break
                else: raise AssertionError(("removable",u,v))
            print("COUNTEREXAMPLE",json.dumps(dict(outgoing=rows,degree_in_out=deg,
                  deletion_forward_reverse=checks,heavy_L_S_R=cert)),flush=True)
            return True
        print(f"P{idx} SOLVE TIMEOUT; not excluded; cuts={ncuts}; "
              f"conflicts={sat.accum_stats()['conflicts']}",flush=True)

# The proof-generating procedure and hashes can be replayed in a fresh sandbox.
import tempfile
wd = Path(tempfile.mkdtemp(prefix="m13-run3-"))
pats = patterns()
assert len(pats)==7
(wd/"patterns.json").write_text(json.dumps(pats))
checker = None
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    cpp = wd/"check.cpp"
    cpp.write_text(native)
    checker = wd/"check"
    subprocess.run([cc,"-O3","-std=c++11",str(cpp),"-o",str(checker)],check=True)
print("independent checker:", "native two-watch RUP" if checker else "PySAT propagation",
      "artifact directory:",wd,flush=True)
for idx in (2,1,3,4,5,6,0):
    if monotonic()>start+271:
        print(f"P{idx} NOT STARTED",flush=True)
        continue
    if solve(idx,pats[idx],wd,checker,65 if idx==2 else 32): break
```
