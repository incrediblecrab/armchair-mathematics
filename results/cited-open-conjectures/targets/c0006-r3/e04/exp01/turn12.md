```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from hashlib import sha256
import shutil, subprocess
from pysat.solvers import Glucose4

start=monotonic()
V=range(25)
pairs=list(combinations(V,2))

# Check only the dependency cone of the empty clause, by backward RUP.
# A marked line is tested by unit propagation using strictly earlier
# lines. Every non-input reason in that conflict is in turn marked.
checker=r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct DB {
    int n;
    vector<vector<int>> C,W;
    vector<int> unit,empty,trail,why,seen,litval;
    int tick=0;
    DB(int n):n(n),W(2*n+2),why(n+1),seen(n+1),litval(n+1){}
    int idx(int x){return 2*abs(x)+(x<0);}
    int val(int x){return x<0?-litval[-x]:litval[x];}
    int push(int x,int id){
        if(val(x)<0)return 0;
        if(!val(x)){trail.push_back(x);litval[abs(x)]=x<0?-1:1;why[abs(x)]=id;}
        return 1;
    }
    void add(vector<int> a,bool inert=false){
        int id=C.size(); C.push_back(move(a)); auto &c=C.back();
        if(inert)return;
        if(!c.size())empty.push_back(id);
        else if(c.size()==1)unit.push_back(id);
        else{W[idx(c[0])].push_back(id);W[idx(c[1])].push_back(id);}
    }
    // Limits are nonincreasing throughout each use of the database.
    int propagate(int limit){
        if(!empty.empty() && empty[0]<limit)return empty[0];
        for(int id:unit){if(id>=limit)break;if(!push(C[id][0],id))return id;}
        for(size_t h=0;h<trail.size();++h){
            int x=-trail[h];
            auto &w=W[idx(x)];
            size_t k=0;
            while(k<w.size()){
                int id=w[k];
                if(id>=limit){w[k]=w.back();w.pop_back();continue;}
                auto &c=C[id];
                if(c[1]==x)swap(c[0],c[1]);
                if(c[0]!=x){cerr<<"broken watch\n";exit(3);}
                if(val(c[1])>0){++k;continue;}
                size_t j=2;
                while(j<c.size() && val(c[j])<0)++j;
                if(j<c.size()){
                    swap(c[j],c[0]);W[idx(c[0])].push_back(id);
                    w[k]=w.back();w.pop_back();
                }else if(!push(c[1],id))return id;
                else ++k;
            }
        }
        return -1;
    }
    void reset(){for(int x:trail)litval[abs(x)]=0;trail.clear();}
};
int main(int argc,char**argv){
    ifstream in(argv[1]),pf(argv[2]); string tag,cnf;
    int n,num; if(!(in>>tag>>cnf>>n>>num)||tag!="p"||cnf!="cnf")return 2;
    DB raw(n),db(n);
    for(int i=0;i<num;++i){vector<int> c;int x;
        do{if(!(in>>x)||abs(x)>n)return 2;if(x)c.push_back(x);}while(x);
        raw.add(move(c));
    }
    if(raw.propagate(num)>=0){cout<<"VERIFIED original CNF is unit-inconsistent\n";return 0;}
    // The following simplification uses only permanent original-CNF units.
    auto put=[&](const vector<int>&cl){
        vector<int> c;
        for(int x:cl){
            if(raw.val(x)>0){db.add({},true);return;}
            if(raw.val(x)<0)continue;
            c.push_back(x);
        }
        sort(c.begin(),c.end());
        c.erase(unique(c.begin(),c.end()),c.end());
        for(int x:c)if(x<0&&binary_search(c.begin(),c.end(),-x)){db.add({},true);return;}
        db.add(move(c));
    };
    for(auto &c:raw.C)put(c);
    string line;int steps=0;
    while(getline(pf,line)){
        if(line.empty()||line[0]=='d')continue;
        istringstream s(line);int x;vector<int> c;
        for(;;){if(!(s>>x)||abs(x)>n)return 2;if(!x)break;c.push_back(x);}
        put(c);++steps;
    }
    // Check an additional empty goal (also handles proofs omitting it).
    int goal=db.C.size();db.add({});
    vector<unsigned char> mark(goal+1);mark[goal]=1;
    int checked=0;
    for(int id=goal;id>=num;--id)if(mark[id]){
        ++checked;
        auto &c=db.C[id];
        for(int x:c)if(!db.push(-x,-1))return 4;
        int conf=db.propagate(id);
        if(conf<0){cerr<<"NOT RUP at addition "<<id-num+1<<"\n";return 1;}
        vector<int> todo={conf};
        ++db.tick;
        while(!todo.empty()){
            int u=todo.back();todo.pop_back();
            if(u>=id)return 4;
            if(u>=num)mark[u]=1;
            for(int x:db.C[u]){
                // Non-false literals include a unit reason's own consequent.
                if(db.val(x)>=0)continue;
                int v=abs(x);
                if(db.seen[v]==db.tick)continue;
                db.seen[v]=db.tick;
                if(db.why[v]>=0)todo.push_back(db.why[v]);
            }
        }
        db.reset();
    }
    cout<<"RUP VERIFIED: "<<checked<<" core additions including empty goal, "
        <<steps<<" proof additions, "<<raw.trail.size()<<" original root assignments\n";
}
'''

def ap(G):
    n=len(G)
    L=R=[1]*n
    for d in range(1,n):
        ll=[];rr=[]
        for i in range(n-d):
            j=i+d
            ll.append(max(L[i],1+R[i+1] if G[i][j] else 1))
            rr.append(max(R[i+1],1+L[i] if G[i][j] else 1))
        if max(ll)>=8:return True
        L,R=ll,rr
    return False

profiles=[[] for _ in range(15)]
for ss in combinations(range(14),7):
    S=set(ss)
    if any(2*sum(j<t for j in S)<t for t in range(1,15)):continue
    for c in range(15):
        seq=list(range(14-c,14))+list(range(14-c))
        G=[[False]*14 for _ in range(14)]
        for i,j in combinations(range(14),2):
            a,b=sorted((seq[i],seq[j]))
            G[i][j]=G[j][i]=not(a in S and b not in S)
        if ap(G):continue
        word=sum(1<<j for j,t in enumerate(seq) if t in S)
        forbidden=[]
        for left in (True,False):
            for h in (range(c+1) if left else range(c,15)):
                order=list(range(c))+[-1]+list(range(c,14))
                order.insert(h if left else h+1,-2)
                for plus in (True,False):
                    J=[[False]*16 for _ in range(16)]
                    for i,j in combinations(range(16),2):
                        a,b=order[i],order[j]
                        if min(a,b)>=0:blue=G[a][b]
                        elif {a,b}=={-1,-2}:blue=True
                        elif -1 in (a,b):blue=False
                        else:
                            r=max(a,b)
                            blue=(r<h if (r<c)==left else r>=c)==plus
                        J[i][j]=J[j][i]=blue
                    if ap(J):forbidden.append((left,h,plus))
        profiles[c].append((word,tuple(forbidden)))
assert sum(map(len,profiles))==188

class CNF:
    def __init__(self):self.n=1;self.C=[[1]]
    def var(self):self.n+=1;return self.n
    def add(self,*xs):
        if 1 not in xs:self.C.append([x for x in xs if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b):return -1
        if a==1:return b
        if b==1:return a
        z=self.var()
        self.add(-z,a);self.add(-z,b);self.add(z,-a,-b)
        return z
    def OR(self,a,b):return -self.AND(-a,-b)
    def scan(self,ls,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in ls:
            p=rows[-1]
            if cap:self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1:z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z);self.add(-b,-x,z)
                    self.add(-z,a,b);self.add(-z,a,x)
                q.append(z)
            rows.append(q)
        return rows
    def exactlyone(self,ls):
        self.add(*ls)
        for a,b in combinations(ls,2):self.add(-a,-b)

f=CNF()
B={e:f.var() for e in pairs}
def blue(a,b):return B[min(a,b),max(a,b)]
H={};O={};P={}
for a,b in pairs:
    x=f.var()
    H[a,b],H[b,a]=x,-x
    for v,w in ((a,b),(b,a)):
        O[v,w]=f.AND(-blue(v,w),H[v,w])
        P[v,w]=f.AND(blue(v,w),H[v,w])
for a,b,c in combinations(V,3):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        f.add(-H[v,u],blue(v,w),blue(w,u))
for a,b,c,d in combinations(V,4):f.add(blue(a,b),blue(b,c),blue(c,d),blue(a,d))
prev={(i,j):1 for i in V for j in range(i,25)}
for s in range(2,9):
    cur={}
    for d in range(s-1,25):
        for i in range(25-d):
            j=i+d
            skip,tail=(((i,j-1),(i+1,j)) if s%2==0 else ((i+1,j),(i,j-1)))
            z=-1 if s==8 else f.var()
            cur[i,j]=z
            f.add(-cur.get(skip,-1),z);f.add(-blue(i,j),-prev[tail],z)
    prev=cur
for inside in (False,True):
    p=B;misses=[]
    for t in range(6):
        q={};rows=(t%2==0) if inside else (t%2==1)
        for v in V:
            line=([(v,w) for w in V if (v,w) in p] if rows else [(w,v) for w in V if (w,v) in p])
            if (rows and not inside) or (not rows and inside):line.reverse()
            if not line:continue
            seen=-1
            for e in line:
                if seen!=-1:q[e]=f.AND(p[e],seen)
                seen=f.OR(seen,p[e])
            misses.append(-seen)
        p=q
    for z in p.values():f.add(-z)
    f.add(f.scan(misses,3,True)[-1][3])
missin=[];missout=[];defect={}
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    inc=f.scan([O[w,v] for w in cyc],7,True)
    out=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
    f.add(inc[-1][6]);f.add(out[0][6])
    mi,mo=-inc[-1][7],-out[0][7]
    missin.append(mi);missout.append(mo)
    defect[v]=[1,f.OR(mi,mo),f.AND(mi,mo),-1]
    for i in V:
        for j in range(1,8):f.add(-inc[i][j],-out[i][8-j])
f.exactlyone(missin);f.exactlyone(missout)
f.add(f.scan([defect[v][j] for v in V for j in (1,2)],2,True)[-1][2])
def ge(row,k):return 1 if k<=0 else row[k] if k<len(row) else -1
for v in V:
    line=[w for w in V if w!=v];cyc=[(v+t)%25 for t in range(1,25)]
    rp=f.scan([-blue(v,w) for w in line],14,True)
    bp=f.scan([blue(v,w) for w in line],12,True)
    f.add(bp[-1][10])
    for j in (1,2):
        f.add(-bp[-1][10+j],defect[v][j]);f.add(bp[-1][10+j],-defect[v][j])
        f.add(rp[-1][15-j],defect[v][j]);f.add(-rp[-1][15-j],-defect[v][j])
    rank=[f.var() for _ in range(14)]
    gap={(left,h,plus):f.var() for left in (True,False) for h in range(15) for plus in (True,False)}
    for i,w in enumerate(line):
        for h in range(max(0,i-12),min(i,14)+1):
            guards=(-ge(rp[i],h),ge(rp[i],h+1))
            if h<14:
                f.add(*guards,-O[v,w],rank[h]);f.add(*guards,-O[w,v],-rank[h])
            f.add(*guards,-P[v,w],gap[w<v,h,True]);f.add(*guards,-P[w,v],gap[w<v,h,False])
    opts=[]
    for c,patterns in enumerate(profiles):
        if c>v or 14-c>24-v:continue
        local=[]
        for word,forbidden in patterns:
            z=f.var();local.append(z);opts.append(z)
            f.add(-z,-defect[v][1]);f.add(-z,ge(rp[v],c));f.add(-z,-ge(rp[v],c+1))
            for h,x in enumerate(rank):f.add(-z,x if word>>h&1 else -x)
            for key in forbidden:f.add(-z,-gap[key])
        f.add(defect[v][1],-ge(rp[v],c),ge(rp[v],c+1),*local)
    f.add(defect[v][1],*opts)
    def pre(ls,k):return f.scan(ls,k)
    def suf(ls,k):return f.scan(ls[::-1],k)[::-1]
    a=pre([-P[v,w] for w in cyc],13);b=suf([H[v,w] for w in cyc],13)
    c=pre([H[w,v] for w in cyc],13);d=suf([-P[w,v] for w in cyc],13)
    r=pre([-blue(v,w) for w in cyc],12);s=suf([-blue(v,w) for w in cyc],12)
    o=pre([O[v,w] for w in cyc],3);t=suf([O[w,v] for w in cyc],3)
    for i,w in enumerate(cyc):
        for x,p,q in ((O[v,w],a[i],b[i+1]),(O[w,v],c[i],d[i+1])):
            for extra in range(3):
                bound=11+extra
                for k in range(max(0,bound-(23-i)),min(bound,i)+1):
                    f.add(-x,-ge(p,k),-ge(q,bound-k),defect[w][extra+1])
        for x,row in ((P[v,w],r[i]),(P[w,v],s[i+1])):
            for extra in range(3):f.add(-x,-ge(row,10+extra),defect[w][extra+1])
        for x,row,k in ((O[v,w],t[i+1],3),(O[w,v],o[i],3),
                        (P[v,w],s[i+1],5),(P[w,v],r[i],5)):
            for dv in range(3):
                for dw in range(3):
                    if k>dv+dw:f.add(-x,defect[v][dv+1],defect[w][dw+1],ge(row,k-dv-dw))

with TemporaryDirectory() as td:
    d=Path(td)
    (d/"check.cc").write_text(checker)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(d/"check.cc"),"-o",str(d/"check")],check=True)
    # Regression: a small non-unit UNSAT formula needs a learned unit.
    (d/"toy.cnf").write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
    (d/"toy.p").write_text("1 0\n0\n")
    subprocess.run([d/"check",d/"toy.cnf",d/"toy.p"],check=True)
    (d/"toy.cnf").write_text("p cnf 2 3\n1 2 0\n1 -2 0\n-1 2 0\n")
    assert subprocess.run([d/"check",d/"toy.cnf",d/"toy.p"],capture_output=True).returncode==1
    with (d/"126.cnf").open("wb") as stream:
        stream.write(f"p cnf {f.n} {len(f.C)}\n".encode())
        for clause in f.C:stream.write((" ".join(map(str,clause))+" 0\n").encode())
    with (d/"126.cnf").open("rb") as stream:ch=__import__("hashlib").file_digest(stream,"sha256").hexdigest()
    assert ch=="47810193bb8cb7eeab93a02913144d2247ecf404d4f376cecfcdf0b1e948e1e8"
    print("blue 126 CNF reproduced",ch,flush=True)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as solver:
        timer=Timer(150,solver.interrupt);timer.start()
        try:ans=solver.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print("blue 126 solver result",ans,"conflicts",solver.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            pos=set(solver.get_model())
            bits="".join("0" if B[e] in pos else "1" for e in pairs)
            E={e for e,x in zip(pairs,bits,strict=True) if x=="1"}
            mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
                   for a,b,c,d in combinations(V,4))
            paths=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
                      and (c,g) not in E and (c,f) not in E and (d,f) not in E
                      and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
            print("lex red bits",bits,"independent (blue,MC4,AP8)",(300-len(E),mc,paths),
                  "over 12650 and 1081575 tuples",flush=True)
            assert (300-len(E),mc,paths)==(126,0,0)
        elif ans is False:
            proof=solver.get_proof() or []
            with (d/"126.p").open("wb") as stream:
                for l in proof:stream.write((l+"\n").encode())
            del proof
    if ans is False:
        with (d/"126.p").open("rb") as stream:ph=__import__("hashlib").file_digest(stream,"sha256").hexdigest()
        print("proof sha256",ph,flush=True)
        assert ph=="f2639dcaeb5dc93f93066e42446084d6e9098be7305301f32a2f872d4d48e91e"
        try:
            p=subprocess.run([d/"check",d/"126.cnf",d/"126.p"],timeout=max(1,286-(monotonic()-start)))
            print("independent backward checker exit",p.returncode,"total seconds",round(monotonic()-start,2),flush=True)
        except subprocess.TimeoutExpired:
            print("independent backward check timed out; no verified conclusion",flush=True)
```
