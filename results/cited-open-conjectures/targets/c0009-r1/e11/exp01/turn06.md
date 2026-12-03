```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from hashlib import sha256
import os, shutil, subprocess
import numpy as np
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

def instance(c):
    n = 27
    f = []
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    def add(*cl):
        f.append(list(cl))

    def AND(x,y):
        z = new()
        add(-z,x); add(-z,y); add(-x,-y,z)
        return z

    def OR(xs):
        xs = list(xs)
        if len(xs)==1: return xs[0]
        z = new()
        for x in xs: add(-x,z)
        add(-z,*xs)
        return z

    def atmost(xs,k):
        nonlocal nv
        if len(xs)>k:
            enc = CardEnc.atmost(xs,bound=k,top_id=nv,encoding=EncType.seqcounter)
            nv = enc.nv
            f.extend(enc.clauses)

    def thresh(xs):
        if len(xs)<=1: return [None]+xs
        m = len(xs)//2
        a,b = thresh(xs[:m]),thresh(xs[m:])
        z = [None]+[new() for _ in range(min(4,len(xs)))]
        for i in range(len(a)):
            for j in range(len(b)):
                if 1<=i+j<len(z):
                    add(*([-a[i]] if i else []),*([-b[j]] if j else []),z[i+j])
        for k in range(2,len(z)): add(-z[k],z[k-1])
        return z

    E = {ij:new() for ij in combinations(range(n),2)}
    D = {}
    for k in range(2,8):
        d = {}
        for gap in range(k-1,n):
            for i in range(n-gap):
                j = i+gap
                for o in (0,1):
                    q = [E[i,j]]
                    if k>2:
                        q.append(-D[(1,i+1,j) if o==0 else (0,i,j-1)])
                    if k<7:
                        z = d[o,i,j] = new()
                        if gap>=k:
                            add(-d[(0,i,j-1) if o==0 else (1,i+1,j)],z)
                        q.append(z)
                    add(*q)
        D = d

    H = {(1,i,j):v for (i,j),v in E.items()}
    for k in (2,3):
        for i in range(n):
            for j in range(i+k,n):
                H[k,i,j] = OR(AND(H[k-1,i,t],E[t,j]) for t in range(i+k-1,j))

    A,Z = {},{}
    for v in range(n):
        L = {k:[H[k,i,v] for i in range(v-k+1)] for k in (1,2,3)}
        R = {k:[H[k,v,j] for j in range(v+k,n)] for k in (1,2,3)}
        for k in (1,2,3): A[k,v],Z[k,v] = OR(L[k]),OR(R[k])
        for r,s in ((1,3),(2,2),(3,1)):
            for i,x in enumerate(L[r]):
                for j,y in enumerate(R[s],v+s): add(-x,-y,-E[i,j])
            if min(len(L[r]),len(R[s]))>=3 and max(len(L[r]),len(R[s]))>=4:
                p,q = thresh(L[r]),thresh(R[s])
                if len(p)>4: add(-p[4],-q[3])
                if len(q)>4: add(-p[3],-q[4])

    for T,rev in ((A,False),(Z,True)):
        for k in range(2,6):
            for v in range(n):
                others = range(v+1,n) if rev else range(v)
                ws = [AND(T[k-1,u],E[min(u,v),max(u,v)]) for u in others]
                if k<=3:
                    for w in ws: add(-w,T[k,v])
                    add(-T[k,v],*ws)
                else: T[k,v] = OR(ws)
                add(-T[k,v],T[k-1,v])
        for k in range(5):
            atmost([AND(T[k,v],-T[k+1,v]) if k else -T[1,v] for v in range(n)],6)
            if 1<=k<=4: atmost([-T[k,v] for v in range(n)],6*k)

    assert (nv,len(f))==(18734,65469)
    for t in range(2,c):
        f.extend([[-A[2,t],-Z[3,t]],[-Z[2,26-t],-A[3,26-t]]])
    f.extend([[A[2,c]],[Z[3,c]]])
    ws = []
    for d in range(c+1,27-c):
        w = new()
        ws.append(w)
        f.extend([[-w,E[c,d]],[-w,Z[2,d]],[-E[c,d],-Z[2,d],w]])
    f.append(ws)
    return f,nv,E

checker = r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Hash {
    size_t operator()(const vector<int>& a) const {
        size_t h=1;
        for(int x:a) h=(h^size_t(x+1))*1099511628211ULL;
        return h;
    }
};
struct Watch {int id,block;};
struct DB {
    vector<signed char> val;
    vector<vector<int>> bin,cls;
    vector<vector<Watch>> watch;
    unordered_map<vector<int>,pair<int,int>,Hash> active;
    vector<int> trail;
    size_t head=0;
    bool bad=false;
    DB(int n): val(2*n),bin(2*n),watch(2*n) {}
    bool putlit(int x) {
        if(val[x]) return val[x]>0;
        val[x]=1;val[x^1]=-1;trail.push_back(x);return true;
    }
    bool prop() {
        while(head<trail.size()) {
            int p=trail[head++]^1;
            for(int y:bin[p]) if(!putlit(y)) return false;
            auto& w=watch[p];
            size_t j=0;
            for(size_t i=0;i<w.size();++i) {
                Watch z=w[i];
                auto& a=cls[z.id];
                if(a.empty()) continue;
                if(val[z.block]>0) {w[j++]=z;continue;}
                if(a[0]==p) swap(a[0],a[1]);
                if(a[1]!=p) abort();
                int b=a[0];
                if(val[b]<=0) {
                    size_t k=2;
                    while(k<a.size() && val[a[k]]<0) ++k;
                    if(k<a.size()) {
                        swap(a[k],a[1]);
                        watch[a[1]].push_back({z.id,b});
                        continue;
                    }
                    if(!putlit(b)) {
                        w[j++]={z.id,b};
                        while(++i<w.size()) w[j++]=w[i];
                        w.resize(j);
                        return false;
                    }
                }
                w[j++]={z.id,b};
            }
            w.resize(j);
        }
        return true;
    }
    bool rup(const vector<int>& q) {
        if(bad) return true;
        size_t top=trail.size();
        bool ok=true;
        for(int x:q) if(!putlit(x^1)) {ok=false;break;}
        if(ok) ok=prop();
        while(trail.size()>top) {
            int x=trail.back();trail.pop_back();val[x]=val[x^1]=0;
        }
        head=top;
        return !ok;
    }
    void install(const vector<int>& q,bool learned) {
        if(bad) return;
        vector<int> a;
        for(int x:q) {
            if(val[x]>0) return;
            if(!val[x]) a.push_back(x);
        }
        if(a.empty()) {bad=true;return;}
        if(a.size()==1) {bad=!putlit(a[0]) || !prop();return;}
        if(a.size()==2) {
            bin[a[0]].push_back(a[1]);bin[a[1]].push_back(a[0]);return;
        }
        int id=cls.size();
        if(learned) {
            auto key=q;sort(key.begin(),key.end());
            auto it=active.emplace(move(key),make_pair(id,1));
            if(!it.second) {++it.first->second.second;return;}
        }
        watch[a[0]].push_back({id,a[1]});watch[a[1]].push_back({id,a[0]});
        cls.push_back(move(a));
    }
    void drop(vector<int>& q) {
        if(q.size()<3) return;
        sort(q.begin(),q.end());
        auto it=active.find(q);
        if(it!=active.end() && --it->second.second==0) {
            vector<int>().swap(cls[it->second.first]);active.erase(it);
        }
    }
};
bool parse(const string& s,size_t p,int n,vector<int>& q) {
    q.clear();
    while(p<s.size()) {
        while(p<s.size() && (unsigned char)s[p]<=32) ++p;
        if(p==s.size()) return false;
        bool neg=s[p]=='-';
        if(neg) ++p;
        if(p==s.size() || s[p]<'0' || s[p]>'9') return false;
        int x=0;
        while(p<s.size() && s[p]>='0' && s[p]<='9') {
            x=10*x+s[p++]-'0';
            if(x>n) return false;
        }
        if(!x) {
            while(p<s.size() && (unsigned char)s[p]<=32) ++p;
            return p==s.size() && !neg;
        }
        q.push_back(2*(x-1)+neg);
    }
    return false;
}
int main(int argc,char** argv) {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n=atoi(argv[2]); DB db(n);
    ifstream base(argv[1]);string s;vector<int> q;
    if(!base) return 2;
    while(getline(base,s)) {
        if(!parse(s,0,n,q)) return 3;
        db.install(q,false);
    }
    long long count=0;
    while(getline(cin,s)) {
        bool del=!s.empty() && s[0]=='d';
        if(!parse(s,del?1:0,n,q)) return 4;
        if(del) {db.drop(q);continue;}
        ++count;
        if(!db.rup(q)) {cerr<<"not RUP at "<<count<<"\n";return 5;}
        if(q.empty()) {cout<<count<<"\n";return 0;}
        db.install(q,true);
    }
    cerr<<"missing explicit empty\n";return 6;
}
'''

def serialize(f):
    return ''.join(' '.join(map(str,cl))+' 0\n' for cl in f).encode()

def main(tmp):
    cc = shutil.which('g++') or shutil.which('clang++')
    assert cc is not None
    src,exe,path = tmp/'rup.cpp',tmp/'rup',tmp/'clauses'
    src.write_text(checker)
    subprocess.run([cc,'-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    path.write_text('1 2 0\n')
    assert subprocess.run([str(exe),str(path),'2'],input=b'0\n',capture_output=True).returncode==5
    path.write_text('1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n')
    assert subprocess.run([str(exe),str(path),'2'],input=b'1 0\n0\n',capture_output=True).stdout==b'2\n'
    assert sha256(serialize(instance(6)[0])).hexdigest()=='766d1309e11b55b9ddfcbf8e163a91e49c30ab68890a348390d86bf98eccd8dc'

    f,top,E = instance(7)
    cnf = serialize(f)
    path.write_bytes(cnf)
    print('canonical pivot 7:',top,'variables,',len(f),'clauses, CNF sha256',sha256(cnf).hexdigest(),flush=True)
    begin = monotonic()
    with Glucose4(bootstrap_with=f,with_proof=True) as sl:
        tm = Timer(133,sl.interrupt)
        tm.start()
        try: ans = sl.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join(); sl.clear_interrupt()
        print('status',ans,'conflicts',sl.accum_stats()['conflicts'],
              'solve seconds',round(monotonic()-begin,2),flush=True)
        if ans is None: return
        if ans is True:
            pos = {x for x in sl.get_model() if x>0}
            B = np.zeros((27,27),dtype=np.int64)
            for ij,x in E.items(): B[ij] = int(x in pos)
            counts = []
            for p in ((0,6,1,5,2,4,3),(6,0,5,1,4,2,3)):
                pairs = [tuple(sorted(t)) for t in zip(p,p[1:])]
                counts.append(sum(all(B[S[i],S[j]]==0 for i,j in pairs)
                                  for S in combinations(range(27),7)))
            counts.append(int((B*np.linalg.matrix_power(B,4)).sum()))
            print('identity, reflection, blue cycle:',counts,'lex blue bits:',
                  ''.join(str(int(B[ij])) for ij in E),flush=True)
            assert counts==[0,0,0]
            return
        pf = os.fdopen(os.dup(sl.prfile.fileno()),'rb')
    with pf:
        pf.seek(0)
        h = sha256()
        while buf:=pf.read(1<<20): h.update(buf)
        print('proof bytes',pf.tell(),'raw sha256',h.hexdigest(),flush=True)
        pf.seek(0)
        t = monotonic()
        result = subprocess.run([str(exe),str(path),str(top)],stdin=pf,capture_output=True)
        if result.returncode:
            raise RuntimeError((result.returncode,result.stderr))
        count = int(result.stdout)
        print('CHECKED pivot 7, RUP additions',count,'explicit empty, check seconds',
              round(monotonic()-t,2),flush=True)
        counts = [51536,175060,290898,420291,647693,count,374956,139520,63352,19476,9314]
        print('pivots 2..12:',counts,'total checked additions:',sum(counts),flush=True)

with TemporaryDirectory(prefix='p7c5_last_',dir='.') as tmp:
    main(Path(tmp).resolve())
```
