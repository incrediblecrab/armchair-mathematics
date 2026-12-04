```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from shutil import which
import subprocess
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
P = list(combinations(V,2))
E = {p:j for j,p in enumerate(P,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
eligible = [10,13,14,15,16,17,18,19,20]
live = {16,48}
order = (0,8,1,7,2,6,3,5,4)

def edge(a,b):
    return E[min(a,b),max(a,b)]

def instance(mask):
    units = [E[p] if j in eligible and mask>>eligible.index(j)&1 else -E[p]
             for j,p in enumerate(L)] + [-E[p] for p in R[:16]]
    fixed = set(units)
    known = fixed.copy()
    T = 10**8
    nv = len(E)
    cs = set()
    gates = {}
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def simp(x):
        return T if x in known else -T if -x in known else x
    def add(*c):
        t = {simp(x) for x in c}
        if T not in t and not any(-x in t for x in t):
            cs.add(tuple(sorted(t-{-T})))

    arc = {p:fresh() for p in P if 1<p[1]-p[0]<27}
    for a,b,c in combinations(V,3):
        for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                        ((b,c),(a,b),(a,c),-1)):
            if p in arc:
                add(-E[x],-E[y],d*arc[p])

    @cache
    def make(andgate,xs):
        z = fresh()
        gates[z] = andgate,xs
        if andgate:
            for x in xs: add(-z,x)
            add(z,*(-x for x in xs))
        else:
            for x in xs: add(-x,z)
            add(-z,*xs)
        vals = [simp(x) for x in xs]
        if (all(x==T for x in vals) if andgate else T in vals):
            known.add(z)
        elif (-T in vals if andgate else all(x==-T for x in vals)):
            known.add(-z)
        return z

    def gate(andgate,xs):
        xs = set(xs)
        identity = T if andgate else -T
        if -identity in xs: return -identity
        xs.discard(identity)
        if not xs: return identity
        if len(xs)==1: return next(iter(xs))
        return make(andgate,tuple(sorted(xs)))

    def red(a,b):
        x = -edge(a,b)
        return T if x in fixed else x
    def both(x,y): return gate(True,(x,y))
    def either(x,y): return gate(False,(x,y))

    @cache
    def inward(l,r,k,d):
        if not k: return T
        if r-l<k: return -T
        if d:
            skip = inward(l+1,r,k,1)
            tail = inward(l,r-1,k-1,0)
        else:
            skip = inward(l,r-1,k,0)
            tail = inward(l+1,r,k-1,1)
        return either(skip,both(red(l,r),tail))

    terms = []
    def split(lo,hi):
        if hi-lo<8: return
        mid = (lo+hi+1)//2
        @cache
        def A(a,b,k):
            if k==0: return T
            if a<lo or b>hi or (k+1)//2>hi-b+1 or k//2>a-lo: return -T
            return either(A(a,b+1,k),both(red(a,b),B(a-1,b,k-1)))
        @cache
        def B(a,b,k):
            if k==0: return T
            if a<lo or b>hi or (k+1)//2>a-lo+1 or k//2>hi-b: return -T
            return either(B(a-1,b,k),both(red(a,b),A(a,b+1,k-1)))
        for k in range(1,9):
            terms.extend(both(A(a,mid,k),inward(a,mid-1,8-k,0))
                         for a in range(lo,mid))
            terms.extend(both(B(mid-1,b,k),inward(mid,b,8-k,1))
                         for b in range(mid,hi+1))
        split(lo,mid-1)
        split(mid,hi)
    split(0,27)
    root = gate(False,terms)
    add(-root)
    primal = list(gates.items())
    context = {root:{T}}
    for z,(andgate,xs) in reversed(primal):
        ways = context.pop(z,())
        if not ways: continue
        ctx = gate(False,ways)
        if ctx==-T: continue
        for j,x in enumerate(xs):
            if simp(x)==T: continue
            witness = both(ctx,simp(xs[1-j])) if andgate else ctx
            if witness!=-T:
                context.setdefault(x,set()).add(witness)
    for x in E.values():
        if -x not in fixed:
            add(-x,*(context.get(-x,())))

    for m in range(16,512,32):
        if m not in live or (mask in (48,80) and m in (48,80)):
            add(*(-E[R[x]] if m>>j&1 else E[R[x]] for j,x in enumerate(eligible)))
    for side in (0,1):
        for k in (6,7):
            for S in combinations(range(7),k):
                for O in combinations(range(7,28),9-k):
                    t = S+O
                    if side: t=tuple(27-j for j in reversed(t))
                    for s in (t,t[::-1]):
                        q = [s[j] for j in order]
                        c = [edge(a,b) for a,b in zip(q,q[1:])]
                        if sum(-x in fixed for x in c)>=3: add(*c)
    cnf = [[x] for x in sorted(known)]+sorted(cs,key=lambda c:(len(c),c))
    return cnf,units,nv

# Independent RUP replay: binary implications use their own lists; longer
# clauses use two watches with blocking literals. Hashes are only used
# for deletions, never as evidence that an addition is valid.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct W {int id,block;};
struct Checker {
  vector<signed char> v;
  vector<vector<int>> bin,db;
  vector<vector<W>> wl;
  vector<int> trail;
  unordered_map<uint64_t,int> ids;
  size_t head=0; bool conflict=false;
  Checker(int n):v(2*n+2),bin(2*n+2),wl(2*n+2){}
  static int enc(int x){return 2*abs(x)+(x<0);}
  static uint64_t key(const vector<int>& a){
    uint64_t h=0;
    for(int s:a){
      uint64_t z=(uint64_t)enc(s)+0x9e3779b97f4a7c15ULL;
      z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
      z=(z^(z>>27))*0x94d049bb133111ebULL;
      h+=z^(z>>31);
    }
    return h;
  }
  bool put(int x){
    if(v[x])return v[x]>0;
    v[x]=1;v[x^1]=-1;trail.push_back(x);return true;
  }
  bool prop(){
    while(head<trail.size()){
      int f=trail[head++]^1;
      for(int x:bin[f])if(!put(x))return false;
      auto &ws=wl[f];
      for(size_t i=0;i<ws.size();){
        W w=ws[i];
        if(v[w.block]>0){++i;continue;}
        auto &c=db[w.id];
        if(c.empty()){ws[i]=ws.back();ws.pop_back();continue;}
        if(c[0]!=f)swap(c[0],c[1]);
        if(c[0]!=f)abort();
        int other=c[1];
        ws[i].block=other;
        if(v[other]>0){++i;continue;}
        size_t j=2;
        while(j<c.size()&&v[c[j]]<0)++j;
        if(j<c.size()){
          swap(c[0],c[j]);wl[c[0]].push_back({w.id,other});
          ws[i]=ws.back();ws.pop_back();
        }else{
          if(!put(other))return false;
          ++i;
        }
      }
    }
    return true;
  }
  void insert(const vector<int>& a,bool learned){
    if(conflict)return;
    vector<int> c;
    for(int s:a){
      int x=enc(s); if(v[x]>0)return;
      if(!v[x])c.push_back(x);
    }
    sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
    for(size_t j=1;j<c.size();++j)if(c[j]==(c[j-1]^1))return;
    if(c.empty()){conflict=true;return;}
    if(c.size()==1){conflict=!put(c[0])||!prop();return;}
    if(c.size()==2){bin[c[0]].push_back(c[1]);bin[c[1]].push_back(c[0]);return;}
    int id=(int)db.size();
    wl[c[0]].push_back({id,c[1]});wl[c[1]].push_back({id,c[0]});
    db.push_back(move(c));
    if(learned)ids[key(a)]=id;
  }
  void del(const vector<int>& a){
    auto it=ids.find(key(a));
    if(it!=ids.end()){db[it->second].clear();ids.erase(it);}
  }
  bool rup(const vector<int>& a){
    if(conflict)return true;
    size_t root=trail.size();
    bool ok=true;
    for(int s:a)if(!put(enc(-s))){ok=false;break;}
    if(ok)ok=prop();
    while(trail.size()>root){
      int x=trail.back();trail.pop_back();v[x]=v[x^1]=0;
    }
    head=root;return !ok;
  }
};
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  ifstream f(argv[1]);int n,nc;
  if(!(f>>n>>nc))return 2;
  Checker ck(n);vector<int>a;int x;
  for(int j=0;j<nc;++j){
    a.clear();while(f>>x&&x){if(abs(x)>n)return 3;a.push_back(x);}
    if(!f)return 4;
    ck.insert(a,false);
  }
  string line;long long steps=0;
  while(getline(cin,line)){
    const char*p=line.c_str();while(*p==' '||*p=='\t')++p;
    if(!*p)continue;
    bool d=*p=='d';if(d)++p;
    a.clear();
    for(;;){
      char*z;long x=strtol(p,&z,10);
      if(z==p||x < -n||x>n)return 5;
      p=z;if(!x)break;a.push_back((int)x);
    }
    if(d){ck.del(a);continue;}
    if(!ck.rup(a))return 6;
    ++steps;if(a.empty()){cout<<steps<<"\n";return 0;}
    ck.insert(a,true);
  }
  if(!ck.rup({}))return 7;
  cout<<steps+1<<"\n";return 0;
}
'''

def pycheck(cs,f,deadline):
    f.seek(0)
    cnt=0
    with Minisat22() as v:
        ok=True
        for c in cs:
            if ok: ok=v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w=line.split()
            if not w or w[0]==b"d": continue
            assert w[-1]==b"0"
            c=list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]: return None
            cnt+=1
            if not c: return cnt
            if cnt%8192==0 and monotonic()>deadline: return None
            if ok: ok=v.add_clause(c,no_return=False)

def census(model,units):
    pos={x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B=[[False]*28 for _ in V]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F=G=C=s9=s4=0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9+=1
        if not B[a][i]:
            F+=not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                    B[g][d] or B[d][f] or B[f][e])
            G+=not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                    B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4+=1
        C+=B[a][b] and B[b][c] and B[c][d] and B[a][d]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked=[]
with TemporaryDirectory() as td:
    tmp=Path(td)
    exe=tmp/"rup"
    cn=tmp/"cnf"
    compiler=which("g++") or which("clang++")
    native=False
    if compiler:
        src=tmp/"rup.cpp"
        src.write_text(cpp)
        r=subprocess.run([compiler,"-O3","-std=c++17",str(src),"-o",str(exe)],
                         capture_output=True,timeout=25)
        native=r.returncode==0
        if not native: print("compile diagnostic",r.stderr[:300],flush=True)
    if native:
        cn.write_text("3 8\n"+"".join(f"{a} {b} {c} 0\n"
                      for a in (1,-1) for b in (2,-2) for c in (3,-3)))
        assert subprocess.run([exe,cn],input=b"0\n",capture_output=True).returncode!=0
        valid=b"1 2 0\n1 -2 0\n1 0\n-1 2 0\n0\n"
        assert subprocess.run([exe,cn],input=valid,capture_output=True).stdout==b"5\n"
        cn.write_text("3 1\n1 2 3 0\n")
        assert subprocess.run([exe,cn],input=b"1 2 0\n0\n",
                              capture_output=True).returncode!=0
    print("branch 16: independent native RUP checker",native,flush=True)
    for mask in (48,16):
        cs,units,nv=instance(mask)
        if mask==48: assert (nv,len(cs))==(15897,55134)
        sec=min(76 if mask==48 else 135,start+235-monotonic())
        if sec<4: break
        print("normalized left mask",mask,"variables",nv,"clauses",len(cs),
              "solver seconds",round(sec,1),flush=True)
        with Glucose4(bootstrap_with=cs,with_proof=True) as g:
            t=Timer(sec,g.interrupt)
            t.start()
            try:
                ans=g.solve_limited(expect_interrupt=True)
            finally:
                t.cancel()
                t.join()
                g.clear_interrupt()
            print("solver",ans,"conflicts",g.accum_stats()["conflicts"],flush=True)
            if ans is True:
                census(g.get_model(),units)
                break
            if ans is None:
                print("unresolved",mask,flush=True)
                continue
            f=g.prfile
            steps=None
            if native:
                with cn.open("w") as out:
                    print(nv,len(cs),file=out)
                    for c in cs: print(*c,0,file=out)
                f.seek(0)
                try:
                    r=subprocess.run([exe,cn],stdin=f,capture_output=True,
                                     timeout=max(1,start+284-monotonic()))
                    if r.returncode==0: steps=int(r.stdout)
                    else: print("checker rejected",r.returncode,flush=True)
                except subprocess.TimeoutExpired:
                    print("checker timeout",flush=True)
            else:
                steps=pycheck(cs,f,start+284)
            if steps is not None:
                h=sha256()
                cnt=0
                f.seek(0)
                for line in chain(f,(b"0\n",)):
                    w=line.split()
                    if not w or w[0]==b"d": continue
                    cnt+=1
                    h.update(b" ".join(w)+b"\n")
                    if w==[b"0"]: break
                assert cnt==steps
                print("checked normalized mask",mask,"RUP",steps,h.hexdigest(),
                      "elapsed",round(monotonic()-start,1),flush=True)
                checked.append(mask)
                live.remove(mask)
            else:
                print("unresolved proof",mask,flush=True)
print("new checked masks",checked,"branch-16 normalized masks left",sorted(live),
      "whole branch 16 certified:",not live,flush=True)
```
