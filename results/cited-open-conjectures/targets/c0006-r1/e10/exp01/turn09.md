```python
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import os
import subprocess
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Glucose4

clock = monotonic()
n = 27
V = range(n)
E = {p:u for u,p in enumerate(combinations(V,2),1)}
def edge(i,j):
    return E[min(i,j),max(i,j)]

F = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv
def step(old,*term):
    if old is None and len(term)==1:
        return term[0]
    v = fresh()
    prev = [] if old is None else [old]
    if prev:
        F.append([-old,v])
    F.append([-x for x in term]+[v])
    for x in term:
        F.append([-v]+prev+[x])
    return v

P = {}
for i in V:
    for dist in range(2,n-2):
        j = (i+dist)%n
        p = P[i,j] = fresh()
        for d in range(1,dist):
            h = (i+d)%n
            F.append([-edge(i,h),-edge(h,j),p])
for i,h in P:
    for d in range(2,n-(h-i)%n):
        j = (h+d)%n
        F.append([-P[i,h],-P[h,j],-edge(i,j)])

A,O,D,I = {},{},{},{}
for g in range(6,n):
    prev = None
    for b in range(1,g-4):
        prev = A[b,g] = step(prev,-E[b-1,g])
for b in range(1,n-5):
    prev = None
    for g in range(n-1,b+4,-1):
        prev = O[b,g-1] = step(prev,A[b,g],-E[b,g])
for e in range(4,n-2):
    prev = None
    for c in range(e-2,1,-1):
        prev = D[c,e] = step(prev,-E[c+1,e])
for c in range(2,n-4):
    prev = None
    for e in range(c+2,n-2):
        prev = I[c,e+1] = step(prev,D[c,e],-E[c,e])
for f in range(5,n-1):
    sfx = {}
    prev = None
    for c in range(f-3,1,-1):
        prev = sfx[c] = step(prev,I[c,f],-E[c,f])
    prev = None
    for b in range(1,f-3):
        prev = step(prev,O[b,f],-E[b,f])
        F.append([-prev,-sfx[b+1]])

def atmost(lits,k):
    global nv
    enc = CardEnc.atmost(lits,bound=k,top_id=nv,encoding=EncType.seqcounter)
    nv = max(nv,enc.nv)
    F.extend(enc.clauses)
excess,sat = [],[]
for v in V:
    incident = [edge(v,j) for j in V if j!=v]
    atmost(incident,18)
    with ITotalizer(lits=[-u for u in incident],ubound=13,top_id=nv) as tot:
        nv = tot.top_id
        F.extend(tot.cnf.clauses)
        excess.extend(tot.rhs[8:14])
        sat.append(-tot.rhs[8])
atmost(excess,24)
atmost([-x for x in sat],24)
for v in V:
    sel = sat[v]
    cyc = [(v+j)%n for j in range(1,n)]
    ranks = {j:[fresh() for _ in range(3)] for j in cyc}
    for j in cyc:
        z = ranks[j]
        F.append([-sel,-edge(v,j),*z])
        for p in z:
            F.extend([[-p,sel],[-p,edge(v,j)]])
        for p,q in combinations(z,2):
            F.append([-p,-q])
    for i,j in combinations(cyc,2):
        for h in range(3):
            for k in range(h+1):
                F.append([-ranks[i][h],-ranks[j][k],-edge(i,j)])
    for k in range(3):
        atmost([ranks[j][k] for j in cyc],6)

raw = (f"p cnf {nv} {len(F)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
base_hash = sha256(raw).hexdigest()
assert base_hash=="df03fa4fad50e4fe77327bbe4d14bad583b37a6c509fce86cad498ac1edb02d1"
print("unrestricted CNF",nv,len(F),base_hash,flush=True)

def direct(bits,N):
    r = dict(zip(combinations(range(N),2),map(int,bits),strict=True))
    def red(i,j):
        return r[min(i,j),max(i,j)]
    totals = []
    for k,walk,colour in ((5,(0,1,2,3,4,0),1),(7,(0,6,1,5,2,4,3),0)):
        rows = hits = 0
        for t in combinations(range(N),k):
            rows += 1
            hits += all(red(t[i],t[j])==colour for i,j in zip(walk,walk[1:]))
        totals.append((hits,rows))
    return totals
W = "0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000"
low = direct(W,26)
assert low==[(0,65780),(0,657800)]
print("26-vertex lower certificate (copies,subsets):",low,flush=True)

checker = r'''
#include <algorithm>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
struct Reader {
    FILE* f; unsigned char buf[65536]; int i=0,n=0;
    explicit Reader(FILE* f):f(f){}
    int get(){if(i==n){n=fread(buf,1,sizeof(buf),f);i=0;if(!n)return -1;}return buf[i++];}
    int token(){
        int c;do{c=get();if(c<0)return INT_MIN;}while(c<=32);
        if(c=='d')return INT_MAX;
        bool neg=c=='-';if(neg)c=get();
        if(c<'0'||c>'9')abort();
        int t=0;do{t=t*10+c-'0';c=get();}while(c>='0'&&c<='9');
        return neg?-t:t;
    }
};
uint64_t mix(uint64_t a){
    a+=0x9e3779b97f4a7c15ULL;a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
    a=(a^(a>>27))*0x94d049bb133111ebULL;return a^(a>>31);
}
struct Watch{int id,block;};
struct DB{
    vector<signed char> val;vector<int> trail;size_t head=0;
    vector<vector<int>> bin,cs;
    vector<vector<Watch>> w;
    vector<uint64_t> salt;
    unordered_map<uint64_t,int> ids;
    bool conflict=false;
    DB(int n):val(2*n),bin(2*n),w(2*n),salt(2*n){
        for(int i=0;i<2*n;i++)salt[i]=mix(i);
    }
    uint64_t key(const vector<int>& a){
        uint64_t h=a.size()*0x1234fedcba56789ULL;
        for(int x:a)h+=salt[x];return h;
    }
    bool put(int x){
        if(val[x])return val[x]>0;
        val[x]=1;val[x^1]=-1;trail.push_back(x);return true;
    }
    bool prop(){
        while(head<trail.size()){
            int f=trail[head++]^1;
            for(int y:bin[f])if(!put(y))return false;
            auto& ws=w[f];size_t j=0;
            for(size_t i=0;i<ws.size();i++){
                Watch t=ws[i];
                if(val[t.block]>0){ws[j++]=t;continue;}
                auto& c=cs[t.id];if(c.empty())continue;
                if(c[0]==f)swap(c[0],c[1]);
                if(c[1]!=f)abort();
                int y=c[0];t.block=y;
                if(val[y]>0){ws[j++]=t;continue;}
                size_t k=2;while(k<c.size()&&val[c[k]]<0)k++;
                if(k<c.size()){
                    c[1]=c[k];c[k]=f;w[c[1]].push_back({t.id,y});
                }else{
                    ws[j++]=t;
                    if(!put(y)){
                        for(size_t m=i+1;m<ws.size();m++)ws[j++]=ws[m];
                        ws.resize(j);return false;
                    }
                }
            }
            ws.resize(j);
        }
        return true;
    }
    bool rup(const vector<int>& a){
        if(conflict)return true;
        size_t root=trail.size();
        bool ok=true;
        for(int x:a)if(!put(x^1)){ok=false;break;}
        if(ok)ok=prop();
        while(trail.size()>root){
            int x=trail.back();trail.pop_back();val[x]=val[x^1]=0;
        }
        head=root;return !ok;
    }
    void add(const vector<int>& a,bool learned){
        if(conflict)return;
        for(int x:a)if(val[x]>0)return;
        vector<int> c;c.reserve(a.size());
        for(int x:a)if(val[x]==0)c.push_back(x);
        if(c.empty()){conflict=true;return;}
        if(c.size()==1){conflict=!put(c[0])||!prop();return;}
        if(c.size()==2){bin[c[0]].push_back(c[1]);bin[c[1]].push_back(c[0]);return;}
        int id=cs.size();
        w[c[0]].push_back({id,c[1]});w[c[1]].push_back({id,c[0]});
        if(learned)ids[key(a)]=id;
        cs.push_back(move(c));
    }
    void del(const vector<int>& a){
        auto it=ids.find(key(a));if(it==ids.end())return;
        vector<int>().swap(cs[it->second]);ids.erase(it);
    }
};
int lit(int t,int nv){
    if(!t||t==INT_MIN||t==INT_MAX||abs(t)>nv)abort();
    return 2*(abs(t)-1)+(t<0);
}
int main(int argc,char** argv){
    FILE* base=fopen(argv[1],"rb");if(!base)return 2;
    char hdr[128];int nv,nc;
    if(!fgets(hdr,sizeof(hdr),base)||sscanf(hdr,"p cnf %d %d",&nv,&nc)!=2)return 3;
    DB db(nv);Reader br(base);vector<int> c;
    for(int i=0;i<nc;i++){
        c.clear();int t;while((t=br.token())!=0)c.push_back(lit(t,nv));
        db.add(c,false);
    }
    if(br.token()!=INT_MIN)abort();fclose(base);
    Reader pf(stdin);int skip=atoi(argv[2]),seconds=atoi(argv[3]),a=0;
    auto start=chrono::steady_clock::now();
    for(;;){
        int t=pf.token();if(t==INT_MIN){printf("NO_EMPTY %d\n",a);return 4;}
        bool d=t==INT_MAX;if(d)t=pf.token();
        c.clear();while(t){c.push_back(lit(t,nv));t=pf.token();}
        if(d){db.del(c);continue;}
        ++a;
        if(a>skip && !db.rup(c)){printf("NOT_RUP %d\n",a);return 5;}
        if(c.empty()){printf("VERIFIED_EMPTY %d\n",a);return 0;}
        db.add(c,true);
        if(a%4096==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds){
            printf("CHECKPOINT %d\n",a);return 0;
        }
    }
}
'''
hint = "000001111101111111111110100000000011111111111111111000000011111111111111111001111111111111111110100011111111111111111010111111111111111111010000010111111111111110001011111011111111001010111111111111010101111111111110000011111111111000000101111111000111111111110000100111111000101111111101011111110000000101000011111000001010011111000101001010000000000"
phases = [u if b=="1" else -u for u,b in zip(E.values(),hint,strict=True)]
with TemporaryDirectory(prefix="mc5-rup-tail-") as tmp:
    path = Path(tmp)
    (path/"base.cnf").write_bytes(raw)
    (path/"check.cpp").write_text(checker)
    exe = str(path/"check")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"check.cpp"),"-o",exe],check=True)
    s = Glucose4(bootstrap_with=F,with_proof=True)
    s.set_phases(phases)
    ans = None
    while ans is None and monotonic()-clock<232:
        s.conf_budget(18000)
        ans = s.solve_limited()
    print("unrestricted solver",ans,s.accum_stats(),"elapsed",round(monotonic()-clock,2),flush=True)
    if ans is True:
        m = set(s.get_model())
        bits = "".join("1" if u in m else "0" for u in E.values())
        cert = direct(bits,27)
        print("lex 1=red",bits,"direct certificate",cert,flush=True)
        assert cert==[(0,80730),(0,888030)]
        s.delete()
    elif ans is None:
        s.delete()
    else:
        fd = os.dup(s.prfile.fileno())
        s.delete()
        with os.fdopen(fd,"rb") as pf:
            # Authenticate every addition already verified in turns 7 and 8.
            checkpoints = {
                518144:"d12f5ff3ea5f0e4a7fb780fc09e4471ec0902d007fcb66b764572df403291d7d",
                1744896:"b9c38c21f325b95a2733845b4d1a5c7643de8a89a7c9de27fae2a7ddd37dd1e5",
            }
            end = max(checkpoints)
            pf.seek(0)
            h = sha256()
            k = 0
            for line in pf:
                if line.startswith(b"d"):
                    continue
                assert line.strip()!=b"0"
                k += 1
                h.update(line)
                if k in checkpoints:
                    assert h.hexdigest()==checkpoints[k],("different trace",k,h.hexdigest())
                if k==end:
                    break
            assert k==end
            offset = pf.tell()
            pf.seek(0)
            seconds = max(1,int(283-(monotonic()-clock)))
            q = subprocess.run([exe,str(path/"base.cnf"),str(end),str(seconds)],
                               stdin=pf,capture_output=True,text=True,check=True)
            print("native RUP",q.stdout.strip(),flush=True)
            status,last = q.stdout.split()
            last = int(last)
            pf.seek(offset)
            for line in pf:
                if line.startswith(b"d"):
                    continue
                k += 1
                h.update(line)
                if k==last:
                    if status=="VERIFIED_EMPTY":
                        assert line.strip()==b"0"
                    break
            assert k==last
            print("independently checked additions",end+1,"through",last,
                  "cumulative addition SHA-256",h.hexdigest(),flush=True)
            if status=="VERIFIED_EMPTY":
                print("full unrestricted refutation verified; R_ord(MC5,AP7) = 27",flush=True)
```
