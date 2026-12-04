```python
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from hashlib import sha256
import shutil, subprocess
from pysat.solvers import Glucose4

start = monotonic()
V = range(25)
edges = list(combinations(V, 2))

# Independent forward RUP checker. Keep level-zero implications across
# checks, use separate binary implications, and discard deleted learned
# clauses. No SAT search and no previously unchecked prefix is trusted.
checker = r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct W {int id,block;};
struct DB {
    vector<signed char> value;
    vector<int> trail;
    vector<vector<int>> bin,c;
    vector<vector<W>> watch;
    vector<char> live;
    unordered_map<uint64_t,vector<int>> learned;
    int fixed=0;
    DB(int n):value(n+1),bin(2*n+2),watch(2*n+2){}
    int idx(int x) {return 2*abs(x)+(x<0);}
    int val(int x) {return x<0?-value[-x]:value[x];}
    bool push(int x) {
        if(val(x)<0)return false;
        if(!val(x)){value[abs(x)]=x<0?-1:1;trail.push_back(x);}
        return true;
    }
    bool bcp(size_t h) {
        while(h<trail.size()){
            int x=-trail[h++];
            for(int y:bin[idx(x)])if(!push(y))return false;
            auto &w=watch[idx(x)];
            size_t k=0;
            while(k<w.size()){
                auto entry=w[k];
                if(!live[entry.id]){w[k]=w.back();w.pop_back();continue;}
                if(val(entry.block)>0){++k;continue;}
                auto &a=c[entry.id];
                if(a[1]==x)swap(a[0],a[1]);
                if(a[0]!=x){cerr<<"invalid watch\n";exit(3);}
                int y=a[1];
                if(val(y)>0){w[k++].block=y;continue;}
                size_t j=2;
                while(j<a.size()&&val(a[j])<0)++j;
                if(j<a.size()){
                    swap(a[j],a[0]);
                    watch[idx(a[0])].push_back({entry.id,y});
                    w[k]=w.back();w.pop_back();
                }else{
                    w[k++].block=y;
                    if(!push(y))return false;
                }
            }
        }
        return true;
    }
    void reset(){while((int)trail.size()>fixed){
        value[abs(trail.back())]=0;trail.pop_back();
    }}
    uint64_t key(const vector<int>& a){
        uint64_t h=1469598103934665603ULL;
        for(int x:a){h^=uint32_t(x);h*=1099511628211ULL;}
        return h;
    }
    bool insert(const vector<int>& s,bool proof,uint64_t code=0){
        vector<int>a;
        for(int x:s){if(val(x)>0)return true;if(!val(x))a.push_back(x);}
        if(a.empty())return false;
        if(a.size()==1)return push(a[0]);
        if(a.size()==2){
            bin[idx(a[0])].push_back(a[1]);
            bin[idx(a[1])].push_back(a[0]);return true;
        }
        int id=c.size();c.push_back(move(a));live.push_back(1);
        watch[idx(c[id][0])].push_back({id,c[id][1]});
        watch[idx(c[id][1])].push_back({id,c[id][0]});
        if(proof)learned[code].push_back(id);
        return true;
    }
    void erase(uint64_t code){
        auto it=learned.find(code);
        if(it==learned.end())return;
        live[it->second.back()]=0;it->second.pop_back();
        if(it->second.empty())learned.erase(it);
    }
};
bool normalize(vector<int>&a){
    sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
    for(int x:a)if(x<0&&binary_search(a.begin(),a.end(),-x))return false;
    return true;
}
int main(int argc,char**argv){
    ifstream in(argv[1]),pf(argv[2]);string p,t,line;int n,m;
    if(!(in>>p>>t>>n>>m)||p!="p"||t!="cnf"||!pf)return 2;
    DB d(n);
    for(int i=0;i<m;++i){
        vector<int>a;int x;
        do{if(!(in>>x)||abs(x)>n)return 2;if(x)a.push_back(x);}while(x);
        if(normalize(a)&&!d.insert(a,false)){cout<<"VERIFIED original conflict\n";return 0;}
    }
    if(!d.bcp(0)){cout<<"VERIFIED original unit conflict\n";return 0;}
    d.fixed=d.trail.size();
    int steps=0;
    while(getline(pf,line)){
        if(line.empty())continue;
        bool del=line[0]=='d';
        const char* s=line.c_str()+del;
        vector<int>a;
        for(;;){
            char* end;long x=strtol(s,&end,10);
            if(end==s||x< -n||x>n)return 2;
            if(!x)break;
            a.push_back((int)x);s=end;
        }
        bool nt=normalize(a);
        if(del){if(nt)d.erase(d.key(a));continue;}
        ++steps;
        if(!nt)continue;
        bool contrad=false;
        for(int x:a)if(!d.push(-x)){contrad=true;break;}
        if(!contrad)contrad=!d.bcp(d.fixed);
        d.reset();
        if(!contrad){cerr<<"non-RUP addition "<<steps<<"\n";return 1;}
        if(!d.insert(a,true,d.key(a))||!d.bcp(d.fixed)){
            cout<<"RUP VERIFIED "<<steps<<" additions, root contradiction\n";return 0;
        }
        d.fixed=d.trail.size();
    }
    cerr<<"no root contradiction\n";return 1;
}
'''

def has_ap(G):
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
        if has_ap(G):continue
        signs={}
        for left in (True,False):
            for h in (range(c+1) if left else range(c,15)):
                order=list(range(c))+[-1]+list(range(c,14))
                order.insert(h if left else h+1,-2)
                allowed=[]
                for plus in (False,True):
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
                    if not has_ap(J):allowed.append(plus)
                signs[left,h]=tuple(allowed)
        needs=tuple(max(0,3-sum(not G[i][j] for j in range(14) if j!=i))
                    for i in range(14))
        profiles[c].append((tuple(x in S for x in seq),signs,needs))
assert sum(map(len,profiles))==188

class F:
    def __init__(self):self.n=1;self.C=[[1]]
    def var(self):self.n+=1;return self.n
    def add(self,*xs):
        if 1 not in xs:self.C.append([x for x in xs if x!=-1])
    @lru_cache(None)
    def gate(self,a,b):
        z=self.var()
        self.add(-z,a);self.add(-z,b);self.add(z,-a,-b)
        return z
    def AND(self,a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1:return b
        if b==1 or a==b:return a
        return self.gate(min(a,b),max(a,b))
    def OR(self,a,b):return -self.AND(-a,-b)
    def scan(self,xs,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in xs:
            p=rows[-1]
            if cap:self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1:z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z);self.add(-x,-b,z)
                    self.add(-z,a,x);self.add(-z,a,b)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if not k:
            for x in xs:self.add(-x)
        else:self.add(self.scan(xs,k,True)[-1][k])

def ge(row,k):return 1 if k<=0 else row[k] if k<len(row) else -1

def build(m,limit):
    f=F()
    delta=m-125;D=2*delta
    B={e:f.var() for e in edges}
    def b(x,y):return B[min(x,y),max(x,y)]
    H={};O={};P={}
    for x,y in edges:
        z=f.var()
        H[x,y],H[y,x]=z,-z
        for v,w in ((x,y),(y,x)):
            O[v,w]=f.AND(-b(v,w),H[v,w])
            P[v,w]=f.AND(b(v,w),H[v,w])
    for a,c,d in combinations(V,3):
        for x,y,z in ((a,c,d),(c,d,a),(d,a,c)):
            f.add(-H[y,x],b(y,z),b(z,x))
    for a,c,d,e in combinations(V,4):f.add(b(a,c),b(c,d),b(d,e),b(a,e))
    prev={(i,j):1 for i in V for j in range(i,25)}
    for t in range(2,9):
        cur={}
        for width in range(t-1,25):
            for i in range(25-width):
                j=i+width
                x,y=(((i,j-1),(i+1,j)) if t%2==0 else ((i+1,j),(i,j-1)))
                z=-1 if t==8 else f.var()
                cur[i,j]=z
                f.add(-cur.get(x,-1),z);f.add(-b(i,j),-prev[y],z)
        prev=cur
    exc={};rp={};defs=[[],[]]
    for v in V:
        cyc=[(v+t)%25 for t in range(1,25)]
        I=f.scan([O[w,v] for w in cyc],7,True)
        A=f.scan([O[v,w] for w in cyc[::-1]],7,True)[::-1]
        for i in range(25):
            for k in range(1,8):f.add(-I[i][k],-A[i][8-k])
        line=[w for w in V if w!=v]
        rp[v]=f.scan([-b(v,w) for w in line],14,True)
        row=rp[v][-1]
        exc[v]=[1]+[-row[15-k] for k in range(1,D+1)]+[-1]
        f.add(row[14-D])
        for ds,r in zip(defs,(I[-1],A[0])):
            ds.extend(-z for z in r[1:])
            f.add(r[7],exc[v][1])
    for ds in defs:f.exact(ds,delta)
    f.exact([z for v in V for z in exc[v][1:-1]],D)
    f.scan([exc[v][1] for v in V],limit,True)
    for inner in (False,True):
        p=B;vac=[]
        for t in range(6):
            q={};rows=(t%2==0) if inner else (t%2==1)
            for v in V:
                line=([(v,w) for w in V if (v,w) in p] if rows else
                      [(w,v) for w in V if (w,v) in p])
                if not line:continue
                if (rows and not inner) or (inner and not rows):line.reverse()
                seen=-1
                for i,e in enumerate(line):
                    if i:q[e]=f.AND(seen,p[e])
                    seen=f.OR(seen,p[e])
                vac.append(-seen)
            p=q
        for z in p.values():f.add(-z)
        f.exact(vac,129-m)
    for v in V:
        line=[w for w in V if w!=v];pref=rp[v]
        rank=[f.var() for _ in range(14)]
        nr=[[1]+[f.var() for _ in range(3)] for h in rank]
        gap={(left,h,s):f.var() for left in (False,True)
             for h in range(15) for s in (False,True)}
        for i,w in enumerate(line):
            for h in range(max(0,i-(10+D)),min(i,14)+1):
                g=(-ge(pref[i],h),ge(pref[i],h+1))
                if h<14:
                    f.add(*g,-O[v,w],rank[h]);f.add(*g,-O[w,v],-rank[h])
                    for k in range(1,4):f.add(*g,b(v,w),-nr[h][k],exc[w][k])
                for s,p in ((True,P[v,w]),(False,P[w,v])):
                    f.add(*g,-p,gap[w<v,h,s])
        for c,group in enumerate(profiles):
            if c>v or 14-c>24-v:continue
            opts=[]
            for word,signs,needs in group:
                if sum(x>0 for x in needs)>limit or sum(needs)>D:continue
                z=f.var();opts.append(z)
                for h,plus in enumerate(word):
                    f.add(-z,rank[h] if plus else -rank[h])
                    if needs[h]:f.add(-z,nr[h][needs[h]])
                for (left,h),sign in signs.items():
                    for s in (False,True):
                        if s not in sign:f.add(-z,-gap[left,h,s])
            f.add(exc[v][1],-ge(pref[v],c),ge(pref[v],c+1),*opts)
        cyc=[(v+t)%25 for t in range(1,25)]
        def pre(ls,k):return f.scan(ls,k)
        def suf(ls,k):return f.scan(ls[::-1],k)[::-1]
        a=pre([-P[v,w] for w in cyc],11);c=suf([H[v,w] for w in cyc],11)
        d=pre([H[w,v] for w in cyc],11);e=suf([-P[w,v] for w in cyc],11)
        r=pre([-b(v,w) for w in cyc],10);s=suf([-b(v,w) for w in cyc],10)
        o=pre([O[v,w] for w in cyc],3);ii=suf([O[w,v] for w in cyc],3)
        for i,w in enumerate(cyc):
            for z,p,q in ((O[v,w],a[i],c[i+1]),(O[w,v],d[i],e[i+1])):
                for k in range(max(0,11-(23-i)),min(11,i)+1):
                    f.add(-z,-ge(p,k),-ge(q,11-k),exc[w][1])
            for z,p in ((P[v,w],r[i]),(P[w,v],s[i+1])):
                f.add(-z,-ge(p,10),exc[w][1])
            for z,p,k in ((O[v,w],ii[i+1],3),(O[w,v],o[i],3),
                          (P[v,w],s[i+1],5),(P[w,v],r[i],5)):
                for du in range(min(D,k-1)+1):
                    for dw in range(min(D,k-1-du)+1):
                        f.add(-z,exc[v][du+1],exc[w][dw+1],ge(p,k-du-dw))
    f.gate.cache_clear()
    return f,B

def solve(d,m,limit,seconds):
    f,B=build(m,limit)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt);timer.start()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print(m,"at most",limit,"defects: solve",ans,"conflicts",
              s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if B[e] in pos else "1" for e in edges)
            E={e for e,x in zip(edges,bits,strict=True) if x=="1"}
            mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
                   for a,b,c,d in combinations(V,4))
            ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
                   and (c,g) not in E and (c,f) not in E and (d,f) not in E
                   and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
            print("lex red bits",bits,"independent (blue,MC4,AP8)",(300-len(E),mc,ap),
                  "over 12650 and 1081575 tuples",flush=True)
            assert (300-len(E),mc,ap)==(m,0,0)
            return True,None
        if ans is None:return None,None
        name=f"{m}-{limit}"
        cnf=d/(name+".cnf"); pf=d/(name+".rup")
        h=sha256()
        with cnf.open("wb") as w:
            def write(data):w.write(data);h.update(data)
            write(f"p cnf {f.n} {len(f.C)}\n".encode())
            for c in f.C:write((" ".join(map(str,c))+" 0\n").encode())
        ph=sha256()
        with pf.open("wb") as w:
            for line in s.get_proof() or []:
                data=(line+"\n").encode();w.write(data);ph.update(data)
        print(name,"CNF sha256",h.hexdigest(),"proof sha256",ph.hexdigest(),flush=True)
        return False,(cnf,pf)

with TemporaryDirectory() as td:
    d=Path(td)
    (d/"check.cc").write_text(checker)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(d/"check.cc"),"-o",str(d/"check")],check=True)
    (d/"toy.p").write_text("1 0\n0\n")
    for nclauses,last,expected in [(4,"-1 -2 0\n",0),(3,"",1)]:
        (d/"toy.cnf").write_text(f"p cnf 2 {nclauses}\n1 2 0\n1 -2 0\n-1 2 0\n"+last)
        assert subprocess.run([d/"check",d/"toy.cnf",d/"toy.p"],
                              capture_output=True).returncode==expected
    pending=None
    def finish(pending):
        if pending is None:return
        m,k,p=pending
        try:
            text,_=p.communicate(timeout=max(1,start+287-monotonic()))
            print("independent check",m,k,"exit",p.returncode,text.strip(),flush=True)
        except subprocess.TimeoutExpired:
            p.kill();p.communicate()
            print("independent check",m,k,"INCOMPLETE",flush=True)
    try:
        for m,k in ((129,2),(128,2),(127,2),(129,3)):
            left=start+279-monotonic()
            if left<(60 if k==3 else 10):break
            ans,paths=solve(d,m,k,min(left-4,83 if k==2 else left*0.60))
            finish(pending);pending=None
            if ans is True:break
            if paths:
                pending=(m,k,subprocess.Popen([d/"check",*paths],stdout=subprocess.PIPE,
                                               stderr=subprocess.STDOUT,text=True))
        finish(pending);pending=None
    finally:
        if pending is not None and pending[2].poll() is None:
            pending[2].kill();pending[2].wait()
```
