```python
from pathlib import Path
import tempfile, os, sys, time, subprocess, hashlib, json, shutil

mount = Path("/mnt/data")
parent = mount if mount.is_dir() and os.access(mount, os.W_OK) else Path.cwd()
root = Path(tempfile.mkdtemp(prefix="k4-replay-", dir=parent)).resolve()
print("Artifact directory:", root, flush=True)

(root/"verify.py").write_text(r'''
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from struct import Struct,pack
from hashlib import sha256
import subprocess,sys

KEY=Struct("<8B8H")
EXPECTED="a8eae1dbf52eabc856bce3be1771edd3b163874b3809e51140b33a1934ad2308"
GAPS="57e4ca6ff0102553074c490881e9907d48c06ee5a9de69da2f8d791cc12c2201"
def words(w=()):
    if len(w)==8:
        yield w
        return
    for c in range(min(4,max(w,default=-1)+2)):
        if w.count(c)<2:
            yield from words(w+(c,))
@lru_cache(None)
def close(g):
    a=set(g)
    while True:
        b=a|{x&y for x,y in combinations(a,2)}|{x|y for x,y in combinations(a,2)}
        if a==b:return tuple(sorted(a))
        a=b
@lru_cache(None)
def pull(w,b,d):
    return sum(1<<h for h in range(16) if d>>h&1 and w>>(h|b)&1)
@lru_cache(None)
def gapbytes(g):
    return pack("<"+"H"*(len(g)+1),len(g),*g)
def records():
    for c in words():
        d=[1];colors=0
        for b in c:
            colors|=1<<b
            d.append(sum(1<<h for h in range(16) if not h&~colors))
        def rec(i,t,gaps):
            if i<0:
                yield KEY.pack(*c,*t),gaps
                return
            for z in sorted({pull(w,1<<c[i],d[i]) for w in gaps[0]}):
                ts=(z,)+t
                g=close(tuple(sorted({x&d[i] for x in (*ts,32767)})))
                yield from rec(i-1,ts,(g,)+gaps)
        yield from rec(7,(),((32767,),))
def keyfile(path,write=False):
    a,b=sha256(),sha256();n=0
    with Path(path).open("xb" if write else "rb") as f:
        for k,g in records():
            if write:f.write(k)
            elif f.read(24)!=k:raise ValueError(("missing or wrong key",n,k.hex()))
            a.update(k);b.update(k)
            for x in g:b.update(gapbytes(x))
            n+=1
        if not write and f.read(1):raise ValueError("trailing keys")
    if (n,a.hexdigest(),b.hexdigest())!=(111869,EXPECTED,GAPS):
        raise ValueError((n,a.hexdigest(),b.hexdigest()))
    return n
def audit(folder,shard,lo,hi):
    folder,shard=Path(folder).resolve(),Path(shard).resolve()
    cmd=[str(folder/"checker"),str(folder/"keys.bin"),str(shard),str(lo),str(hi)]
    return list(map(int,subprocess.check_output(cmd,text=True).split()))
if __name__=="__main__":
    root=Path(__file__).resolve().parent
    keyfile(root/"keys.bin")
    subprocess.run(["c++","-std=c++17","-O3",str(root/"controller.cpp"),"-o",str(root/"checker")],check=True)
    print(audit(root,sys.argv[1] if len(sys.argv)>1 else root,
                int(sys.argv[2]) if len(sys.argv)>2 else 0,
                int(sys.argv[3]) if len(sys.argv)>3 else 111869))
''',encoding="ascii")

(root/"controller.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using P=unsigned;
using K=array<unsigned char,24>;
using Tot=array<long long,7>;
static const char* label[]={"ordinary.bin","edges.bin","dom.bin"};
K key;
int index_now;
void test(bool ok,const char* why){
    if(!ok){char h[49];for(int i=0;i<24;i++)snprintf(h+2*i,3,"%02x",key[i]);
        throw runtime_error(to_string(index_now)+" "+h+" "+why);}
}
template<class F> void each(P s,F f){for(;s;s&=s-1)f(__builtin_ctz(s));}
struct Node{int j,k,b;P e,d,w;};
struct Arc{int z;P allowed;};
struct Model{
    vector<Node>a;vector<P> can;P L[9]{};
    int n,start=-1;
    Model(){
        P T[8],D[9]{};int pre=0,suf=0;
        for(int i=0;i<=8;i++){
            for(int h=0;h<16;h++){
                if(!(h&~pre))D[i]|=1u<<h;
                if((h|suf)==15)L[8-i]|=1u<<h;
            }
            if(i<8){
                T[i]=key[8+2*i]+256*key[9+2*i];
                pre|=1<<key[i];suf|=1<<key[7-i];
            }
        }
        for(int g=0;g<=8;g++){
            vector<P>s;
            auto put=[&](P v){if(find(s.begin(),s.end(),v)==s.end())s.push_back(v);};
            put(32767&D[g]);for(int i=g;i<8;i++)put(T[i]&D[g]);
            for(size_t i=0;i<s.size();i++)for(size_t j=0;j<i;j++){
                P x=s[i],y=s[j];put(x&y);put(x|y);
            }
            sort(s.begin(),s.end());
            for(P p:s){if(g==0 && (p&1))start=a.size();a.push_back({g,g,0,p,D[g],p});}
            if(g<8){
                int b=1<<key[g];
                auto image=[&](P p){P w=0;each(p,[&](int h){w|=1u<<(h|b);});return w;};
                a.push_back({g,g+1,b,T[g],image(D[g]),image(T[g])});
            }
        }
        n=a.size();test(start>=0,"missing winning start type");
        for(auto v:a)can.push_back(v.w&L[v.k]);
    }
};
struct Cert{
    vector<unsigned char> reps,u;int flags=0;
    int x(int v,int q)const{return (reps[v]>>(4*q))&15;}
};
void readn(istream&f,void*p,size_t n){f.read((char*)p,n);test(bool(f),"truncated record");}
void writen(ostream&f,const void*p,size_t n){f.write((const char*)p,n);test(bool(f),"write failure");}

#ifndef SEARCH
void replay(const Model&m,int mode,const Cert&c,Tot&t){
    int n=m.n,W=(n+7)/8;
    vector<P> seen(2*n),done(2*n);deque<int> queue{2*m.start};
    seen[2*m.start]=1;
    while(!queue.empty()){
        int s=queue.front();queue.pop_front();int v=s/2,q=s%2;
        P H=seen[s]&~done[s];if(!H)continue;done[s]|=H;
        auto a=m.a[v];int x=c.x(v,q);
        test(x!=15 && (m.can[v]>>x&1),"invalid live witness");
        test(!(H&~(m.can[v]&a.d)),"invalid live history");
        if(mode!=2)each(H,[&](int h){test(!(h&~x),"not subset dominated");});
        int cnt=__builtin_popcount(H);t[3]+=cnt;
        for(int z=0;z<n;z++){
            auto b=m.a[z];if(b.j<a.k || !(b.e>>x&1))continue;
            P e=b.e&a.d;
            if((e&~a.w)&&(a.w&~e))continue;
            test(!(H&~b.e),"authorized successor loses an actual history");
            P A=0;each(H,[&](int h){A|=1u<<(h|b.b);});
            test(!(A&32768),"full mask before retirement");
            t[4]+=cnt;
            if(a.k==b.j && b.b==0){t[5]+=cnt;if(!a.b)t[6]+=cnt;}
            int q1=mode==0?(b.b?(c.flags>>(2*b.j+q))&1:q)
                          :(c.u[s*W+z/8]>>(z%8))&1;
            int dest=2*z+q1;P fresh=A&m.L[b.k]&~seen[dest];
            if(fresh){seen[dest]|=fresh;queue.push_back(dest);}
        }
    }
}
int main(int argc,char**argv){
    try{
        if(argc!=5)throw runtime_error("usage: checker KEYS SHARD FIRST END");
        int lo=stoi(argv[3]),hi=stoi(argv[4]);test(0<=lo&&lo<=hi&&hi<=111869,"range");
        ifstream keys(argv[1],ios::binary);test(bool(keys),"keys missing");keys.seekg(24LL*lo);
        array<ifstream,3> fs;array<K,3> heads{};bool more[3]{};
        auto advance=[&](int j){fs[j].read((char*)heads[j].data(),24);
            more[j]=fs[j].gcount()==24;
            if(!more[j])test(fs[j].eof() && fs[j].gcount()==0,"partial stream key");};
        for(int j=0;j<3;j++){fs[j].open(string(argv[2])+"/"+label[j],ios::binary);
            test(bool(fs[j]),"missing certificate stream");advance(j);}
        Tot t{};
        for(index_now=lo;index_now<hi;index_now++){
            readn(keys,key.data(),24);int mode=-1;
            for(int j=0;j<3;j++)if(more[j]&&heads[j]==key){test(mode==-1,"duplicate key");mode=j;}
            test(mode!=-1,"missing certificate");Model m;Cert c;int n=m.n,W=(n+7)/8;
            auto& in=fs[mode];c.reps.resize(n);readn(in,c.reps.data(),n);
            if(mode==0){unsigned char f[2];readn(in,f,2);c.flags=f[0]+256*f[1];}
            else{c.u.resize(2*n*W);readn(in,c.u.data(),c.u.size());
                if(n%8)for(int s=0;s<2*n;s++)test(!(c.u[(s+1)*W-1]>>(n%8)),"padding");}
            t[mode]++;replay(m,mode,c,t);advance(mode);
        }
        test(!more[0]&&!more[1]&&!more[2],"trailing certificate");
        for(auto x:t)cout<<x<<" ";cout<<endl;return 0;
    }catch(const exception&e){cerr<<e.what()<<endl;return 1;}
}
#else
extern "C" void* kissat_init();
extern "C" void kissat_add(void*,int);
extern "C" int kissat_solve(void*);
extern "C" int kissat_value(void*,int);
extern "C" void kissat_release(void*);
struct Sat{
    void*p=kissat_init();int N=0;
    int var(){return ++N;}
    void add(int v){kissat_add(p,v);}
    void cl(initializer_list<int>a){for(int x:a)add(x);add(0);}
    bool on(int v){return kissat_value(p,v)>0;}
    ~Sat(){kissat_release(p);}
};
struct Graph{
    const Model&m;vector<vector<Arc>> ar;vector<P> possible;
    Graph(const Model&m):m(m),ar(m.n),possible(m.n){
        for(int v=0;v<m.n;v++)for(int z=0;z<m.n;z++){
            auto a=m.a[v],b=m.a[z];P e=b.e&a.d,allowed=e&m.can[v];
            if(z!=v && b.j>=a.k && allowed && !((a.w&~e)&&(e&~a.w)))
                ar[v].push_back({z,allowed});
        }
    }
    void actual_bounds(){
        deque<int> q{m.start};possible[m.start]=1;vector<P> done(m.n);
        while(!q.empty()){
            int v=q.front();q.pop_front();P H=possible[v]&~done[v];if(!H)continue;done[v]|=H;
            for(auto arc:ar[v]){
                int z=arc.z;auto b=m.a[z];P A=0;
                each(H&arc.allowed,[&](int h){A|=1u<<(h|b.b);});
                A&=m.can[z]&~possible[z];
                if(A){possible[z]|=A;q.push_back(z);}
            }
        }
    }
};
bool greedy(const Graph&G,int flags,Cert&c){
    const Model&m=G.m;int n=m.n;
    vector<signed char> x(2*n,-1),done(2*n,-1);vector<int> work{2*m.start};
    x[2*m.start]=0;
    for(size_t ix=0;ix<work.size();ix++){
        int s=work[ix],v=s/2,q=s%2,h=x[s];if(done[s]==h)continue;done[s]=h;
        for(auto arc:G.ar[v])if(arc.allowed>>h&1){
            auto b=m.a[arc.z];int a=h|b.b;
            if(!(m.L[b.k]>>a&1))continue;
            int bit=b.b?(flags>>(2*b.j+q))&1:q,d=2*arc.z+bit;
            int h1=x[d]<0?a:(x[d]|a);
            if(x[d]!=h1){
                if(!(m.can[arc.z]>>h1&1))return false;
                x[d]=h1;work.push_back(d);
            }
        }
    }
    c.flags=flags;c.reps.resize(n);c.u.clear();
    for(int v=0;v<n;v++)c.reps[v]=(x[2*v]<0?15:x[2*v])+16*(x[2*v+1]<0?15:x[2*v+1]);
    return true;
}
struct Vars{array<array<int,16>,2>X{},R{};};
bool synthesis(Graph&G,int mode,Cert&c){
    const Model&m=G.m;int n=m.n,slots=mode==1?1:2;
    bool dom=mode==2,ord=mode==0;
    if(dom)G.actual_bounds();
    Sat s;vector<Vars> V(n);vector<int> F(dom?2*n*n:0);int flags[8][2]{};
    for(int v=0;v<n;v++)for(int q=0;q<slots;q++){
        auto &xs=V[v].X[q];each(m.can[v],[&](int x){xs[x]=s.var();});
        each(m.can[v],[&](int x){each(m.can[v]&((1u<<x)-1),[&](int y){
            if(slots==2)s.cl({-xs[x],-xs[y]});
            else each(m.can[v]&((1u<<y)-1),[&](int z){s.cl({-xs[x],-xs[y],-xs[z]});});
        });});
        if(dom && G.possible[v]){
            int active=s.var();
            each(G.possible[v],[&](int h){
                int r=V[v].R[q][h]=s.var();s.cl({-r,active});
            });
            s.add(-active);each(m.can[v],[&](int x){s.add(xs[x]);});s.add(0);
        }
    }
    if(ord)for(auto &row:flags)for(auto &f:row)f=s.var();
    s.cl({dom?V[m.start].R[0][0]:V[m.start].X[0][0]});
    for(int v=0;v<n;v++)for(auto arc:G.ar[v]){
        int z=arc.z;auto b=m.a[z];
        if(!dom)each(arc.allowed,[&](int x){
            int h=x|b.b;if(!(m.L[b.k]>>h&1))return;
            P ys=0;each(m.can[z],[&](int y){if(!(h&~y))ys|=1u<<y;});
            for(int q=0;q<slots;q++){
                auto ob=[&](int m1,int f){
                    s.add(-V[v].X[q][x]);if(f)s.add(f);
                    each(ys,[&](int y){s.add(V[z].X[m1][y]);});s.add(0);
                };
                if(ord && b.b){ob(0,flags[b.j][q]);ob(1,-flags[b.j][q]);}
                else ob(q,0);
            }
        });
        else if(G.possible[v])for(int q=0;q<2;q++){
            int en=s.var(),f=F[(2*v+q)*n+z]=s.var();
            each(arc.allowed,[&](int x){s.cl({-V[v].X[q][x],en});});
            each(G.possible[v],[&](int h){
                int r=V[v].R[q][h],a=h|b.b;
                if(!(b.e>>h&1)||a==15)s.cl({-r,-en});
                else if(m.L[b.k]>>a&1){
                    int y=V[z].R[0][a];
                    if(!y)s.cl({-r,-en});
                    else{s.cl({-r,-en,f,y});s.cl({-r,-en,-f,V[z].R[1][a]});}
                }
            });
        }
    }
    int ans=kissat_solve(s.p);test(ans==10||ans==20,"indeterminate SAT result");
    if(ans==20)return false;
    c.reps.assign(n,255);c.flags=0;c.u.clear();
    for(int v=0;v<n;v++){
        int p[2]={15,15},count=0;
        for(int q=0;q<slots;q++)each(m.can[v],[&](int x){
            if(s.on(V[v].X[q][x])){
                if(slots==2)p[q]=x;
                else{test(count<2,"wrong witness count");p[count++]=x;}
            }
        });
        c.reps[v]=p[0]+16*p[1];
    }
    if(ord){for(int j=0;j<8;j++)for(int q=0;q<2;q++)if(s.on(flags[j][q]))c.flags|=1<<(2*j+q);}
    else{
        int W=(n+7)/8;c.u.resize(2*n*W);
        for(int v=0;v<n;v++)for(int q=0;q<2;q++){
            int row=2*v+q,x=c.x(v,q);
            auto set=[&](int z){c.u[row*W+z/8]|=1u<<(z%8);};
            if(q)set(v);if(x==15)continue;
            for(auto arc:G.ar[v])if(arc.allowed>>x&1){
                int z=arc.z;auto b=m.a[z];int a=x|b.b;
                if(dom){int f=F[row*n+z];if(f&&s.on(f))set(z);}
                else if(m.L[b.k]>>a&1){
                    int y=c.x(z,0);if(y==15||(a&~y)){
                        int y1=c.x(z,1);test(y1!=15 && !(a&~y1),"missing update bit");set(z);
                    }
                }
            }
        }
    }
    return true;
}
extern "C" int generate(const char*keys_path,const char*dir,int lo,int hi,double budget){
    try{
        ifstream keys(keys_path,ios::binary);test(bool(keys),"keys missing");keys.seekg(24LL*lo);
        array<ofstream,3> out;for(int j=0;j<3;j++)out[j].open(string(dir)+"/"+label[j],ios::binary);
        int last=0xaaaa;long long fast=0;auto begin=chrono::steady_clock::now();
        auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-begin).count();};
        for(index_now=lo;index_now<hi;index_now++){
            if(index_now>lo && elapsed()>budget)break;
            readn(keys,key.data(),24);Model m;Graph G(m);Cert c;
            vector<int> tries{last,0xaaaa};int col[4]{};
            for(int j=0;j<8;j++){col[key[j]]|=1<<(2*j);tries.push_back(0xaaaa|(1<<(2*j)));}
            for(int a:col)tries.push_back(0xaaaa|a);
            int mode=0;bool ok=false;
            for(int f:tries)if(greedy(G,f,c)){fast++;ok=true;break;}
            if(!ok){while(mode<3&&!synthesis(G,mode,c))mode++;test(mode<3,"no sufficient controller");}
            if(mode==0)last=c.flags;
            auto &o=out[mode];writen(o,key.data(),24);writen(o,c.reps.data(),c.reps.size());
            if(!mode){unsigned char f[2]={(unsigned char)c.flags,(unsigned char)(c.flags>>8)};writen(o,f,2);}
            else writen(o,c.u.data(),c.u.size());
            if((index_now-lo+1)%20000==0)cout<<"range "<<lo<<": "<<index_now-lo+1
                <<" generated, "<<fast<<" direct, "<<elapsed()<<"s"<<endl;
        }
        cout<<"finished ["<<lo<<","<<index_now<<"), direct="<<fast<<" time="<<elapsed()<<endl;
        return index_now;
    }catch(const exception&e){cerr<<e.what()<<endl;return -1;}
}
#endif
''',encoding="ascii")

(root/"rebuild.py").write_text(r'''
from pathlib import Path
from ctypes import CDLL,c_char_p,c_double,c_int
import hashlib,json,os,shutil,subprocess,sys,time
import pysolvers
import verify

ROOT=Path(__file__).resolve().parent
STREAMS=("ordinary.bin","edges.bin","dom.bin")
def prepare():
    cc=shutil.which("c++")
    src=str(ROOT/"controller.cpp")
    subprocess.run([cc,"-std=c++17","-O3",src,"-o",str(ROOT/"checker")],check=True)
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-DSEARCH",src,
                    str(Path(pysolvers.__file__).resolve()),"-o",str(ROOT/"synth.so")],check=True)
    verify.keyfile(ROOT/"keys.bin",write=not (ROOT/"keys.bin").exists())
def compute(lo,hi,budget):
    shard=ROOT/("range-%06d"%lo)
    shard.mkdir()
    native=CDLL(str(ROOT/"synth.so"))
    native.generate.argtypes=[c_char_p,c_char_p,c_int,c_int,c_double]
    native.generate.restype=c_int
    end=native.generate(os.fsencode(ROOT/"keys.bin"),os.fsencode(shard),lo,hi,budget)
    if end<0:raise RuntimeError("synthesis failed; see key above")
    return summarise(shard,lo,end)
def summarise(shard,lo,end):
    stats=verify.audit(ROOT,shard,lo,end)
    hashes={p:hashlib.sha256((shard/p).read_bytes()).hexdigest() for p in STREAMS}
    info=dict(first=lo,end=end,classes=stats[:3],replay=stats[3:],sha256=hashes)
    (shard/"manifest.json").write_text(json.dumps(info,indent=2)+"\n")
    print(json.dumps(info),flush=True)
    return info
def join(shards):
    shards=sorted(shards,key=lambda x:x["first"])
    if [x["first"] for x in shards]!=[0]+[x["end"] for x in shards[:-1]] or shards[-1]["end"]!=111869:
        raise ValueError("shards do not cover the full range")
    for p in STREAMS:
        with (ROOT/p).open("xb") as out:
            for x in shards:
                with (ROOT/("range-%06d"%x["first"])/p).open("rb") as f:shutil.copyfileobj(f,out)
    verify.keyfile(ROOT/"keys.bin")
    return summarise(ROOT,0,111869)
if __name__=="__main__":
    prepare()
    join([compute(0,111869,1e12)])
''',encoding="ascii")

(root/"FORMAT.txt").write_text("""\
Run python rebuild.py in a fresh copy of the four source/documentation
files. This regenerates the canonical key stream and all three certificate
streams. For standalone verification only verify.py, controller.cpp,
keys.bin, the three certificate streams, Python stdlib and c++ are needed:
python verify.py. No SAT library is linked into the checker.

Key = <8B8H: restricted-growth color indices followed by entry predicates;
bit H of a predicate tests visited mask H. Order: lexicographic on word,
then on reversed entries. Full SHA-256 is recorded in verify.py. The
gap digest hashes each key followed by its nine sorted gap closures, each
a uint16 LE count and that many uint16 LE predicates. Streams are sorted
subsequences of keys. Each record starts with the entire key then n bytes
of witnesses: low/high nibbles for memory 0/1, 15 unused. Types are listed
by gap, uncolored predicates in increasing order then the following colored
occurrence. Ordinary records end with uint16 LE flags, bit 2*j+q giving
the output at colored occurrence j; elsewhere q is unchanged. Other
records end with 2*n rows of ceil(n/8) bytes. Row 2*v+q, bit z (LE),
is the output on type edge v->z, independent of the actual visited mask.

For an empty target Adam wins positionally. Otherwise pad singleton
targets with unreachable second occurrences. Redirect old sink loops to
a common fresh uncolored sink and prepend a forced uncolored start, placed
first. Old sink colors are still visited. Absorb the forced prefix's
updates into q0 when transferring a controller back to the original game.

D_g contains every subset of the colors in the first g occurrences.
Restriction commutes with the union at Adam vertices and intersection at
Eve vertices. A source post-domain mask belongs to every later destination
prefix domain; adding that destination's color puts it in its post-domain.
At colored sources take the image under adding their own color. Every mask
in this image contains that color, and its membership in W is recovered
from the entry predicate. Thus projection preserves successor tests on all
actual histories AND on all selected witnesses. Reverse induction in each
uncolored gap produces nonempty lattice expressions in the later colored
entries and terminal test. This covers any finite number of uncolored
vertices irrespective of where branching or merging occurs.

On a concrete edge restrict the successor entry e to the source domain.
At Eve vertices w is contained in every e; all successors contain the
selected x in w. At Adam vertices each e is contained in w, and at least
one contains x by the union rule. Thus the comparability test covers all
Eve moves and at least one Adam move. At live vertex/bit pairs Adam picks
any such concrete move. The checker propagates all actual masks through
every authorized edge including same-gap edges and same-type edges. It
rejects a full mask before checking retirement. A retired actual mask
omits a color with no later occurrence; nothing on any continuation
can complete it. Arbitrary totalization on unreachable pairs does not
harm retired histories and requires no third memory state.
""",encoding="ascii")

sys.path.insert(0,str(root))
import rebuild
rebuild.prepare()
from concurrent.futures import ProcessPoolExecutor
# Give priority to the previously unchecked suffix; limit concurrency to two.
quota_file=Path("/sys/fs/cgroup/cpu.max")
quota=quota_file.read_text().split() if quota_file.is_file() else ["max","1"]
workers=min(2,len(os.sched_getaffinity(0)),2 if quota[0]=="max" else max(1,int(quota[0])//int(quota[1])))
print("Workers:",workers,"key and gap fingerprints verified",flush=True)
start=time.monotonic()
if workers==2:
    with ProcessPoolExecutor(2) as pool:
        a=pool.submit(rebuild.compute,67101,111869,245.0)
        b=pool.submit(rebuild.compute,0,67101,245.0)
        shards=[a.result(),b.result()]
else:
    shards=[rebuild.compute(67101,111869,245.0)]
    left=245.0-(time.monotonic()-start)
    if shards[0]["end"]==111869 and left>1:
        shards.append(rebuild.compute(0,67101,left))
if sorted((x["first"],x["end"]) for x in shards)==[(0,67101),(67101,111869)]:
    result=rebuild.join(shards)
    print("ALL KEYS PASSED; standalone artifact:",root,flush=True)
else:
    print("Verified intervals in this directory:",[(x["first"],x["end"]) for x in shards],
          "prior separately verified interval: [0,67101)",flush=True)
```
