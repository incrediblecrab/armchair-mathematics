```python
from pathlib import Path
from ctypes import CDLL, c_char_p, c_int, c_double
from hashlib import sha256
import ctypes, gzip, json, os, shutil, struct, subprocess, sys, tempfile, time
import pysolvers

root = Path(tempfile.mkdtemp(prefix="k4-native-audit-", dir=Path.cwd())).resolve()
print("Artifact directory:", root, flush=True)
libpath = str(Path(pysolvers.__file__).resolve())
lib = CDLL(libpath)
symbols = subprocess.check_output(["nm","-D","--defined-only",libpath],text=True).splitlines()
names = {s.split()[-1] for s in symbols if s.split()}
apis = []
for name in sorted(names):
    if name.endswith("_init") and ("kissat" in name or "cadical" in name or "ipasir" in name):
        prefix = name[:-4]
        val = next((s for s in ("value","val","deref") if prefix+s in names),None)
        if val and all(prefix+s in names for s in ("add","solve","release")):
            apis.append((name,prefix+"add",prefix+"solve",prefix+val,prefix+"release"))
apis.append(("lglinit","lgladd","lglsat","lglderef","lglrelease"))
print("Native SAT backends:",[api[0] for api in apis],flush=True)

(root/"common.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using P=unsigned;
constexpr P END=32767, FULL=32768;
int C[8], nb[4]; P T[8],D[9],L[9],hasbit[9];
using Key=array<unsigned char,24>;
Key raw(){
    Key a{};
    for(int i=0;i<8;i++){a[i]=C[i];a[8+2*i]=T[i]&255;a[9+2*i]=T[i]>>8;}
    return a;
}
string hexkey(){
    string s; char b[4]; for(auto x:raw()){snprintf(b,4,"%02x",x);s+=b;} return s;
}
void need(bool x,const char* why){if(!x)throw runtime_error(hexkey()+" "+why);}
template<class F> void each(P p,F f){for(;p;p&=p-1)f(__builtin_ctz(p));}
P image(P p,int b){return (p&hasbit[b])|((p&~hasbit[b])<<b);}
void domains(){
    int pre=0,suf=0;
    for(int g=0;g<=8;g++){
        D[g]=L[8-g]=0;
        for(int h=0;h<16;h++){
            if(!(h&~pre))D[g]|=1u<<h;
            if((h|suf)==15)L[8-g]|=1u<<h;
        }
        if(g<8){pre|=1<<C[g];suf|=1<<C[7-g];}
    }
}
vector<P> gap(int g){
    vector<P>a;
    auto put=[&](P x){if(find(a.begin(),a.end(),x)==a.end())a.push_back(x);};
    put(END&D[g]); for(int j=g;j<8;j++)put(T[j]&D[g]);
    for(size_t i=0;i<a.size();i++)for(size_t j=0;j<i;j++){
        P x=a[i],y=a[j];put(x&y);put(x|y);
    }
    sort(a.begin(),a.end());return a;
}
template<class F> bool suffix(int i,F &f){
    if(i<0)return f();
    int b=1<<C[i];vector<P> es;
    for(P w:gap(i+1)){P p=w&hasbit[b];es.push_back((p|(p>>b))&D[i]);}
    sort(es.begin(),es.end());es.erase(unique(es.begin(),es.end()),es.end());
    for(P e:es){T[i]=e;if(!suffix(i-1,f))return false;}return true;
}
template<class F> bool orders(int i,int used,F &f){
    if(i==8){domains();return suffix(7,f);}
    for(int c=0;c<min(4,used+1);c++)if(nb[c]<2){
        C[i]=c;nb[c]++;bool ok=orders(i+1,max(used,c+1),f);nb[c]--;if(!ok)return false;
    }
    return true;
}
template<class F> void enumerate(F f){
    memset(nb,0,sizeof(nb));
    for(int b:{1,2,4,8})for(int h=0;h<16;h++)if(b&h)hasbit[b]|=1u<<h;
    orders(0,0,f);
}
struct Node{int pre,post,b;P e,d,w;};
struct Model{
    vector<Node>a;int start=-1;
    Model(){
        for(int g=0;g<=8;g++){
            for(P p:gap(g)){
                if(g==0 && (p&1))start=a.size();
                a.push_back({g,g,0,p,D[g],p});
            }
            if(g<8){int b=1<<C[g];a.push_back({g,g+1,b,T[g],image(D[g],b),image(T[g],b)});}
        }
        need(start>=0,"missing winning start type");
    }
};
struct Cert{
    vector<unsigned char> reps,u; int flags=0;
    int x(int v,int q)const{return (reps[v]>>(4*q))&15;}
};
const char* labels[3]={"ordinary","edges","dom"};
void writebytes(ostream &s,const void*p,size_t n){s.write((const char*)p,n);if(!s)throw runtime_error("write error");}
void readbytes(istream &s,void*p,size_t n){s.read((char*)p,n);if(!s)throw runtime_error("short file");}
''',encoding="ascii")

(root/"verify.cpp").write_text(r'''
#include "common.hpp"
using Tot=array<unsigned long long,4>;
void replay(const Model&m,int mode,const Cert&c,Tot &tot){
    int n=m.a.size(),width=(n+7)/8;
    vector<P> seen(2*n),done(2*n);
    deque<int> queue;
    queue.push_back(2*m.start);seen[2*m.start]=1;
    while(!queue.empty()){
        int s=queue.front();queue.pop_front();int v=s/2,q=s%2;
        P H=seen[s]&~done[s];if(!H)continue;done[s]|=H;
        auto a=m.a[v];int x=c.x(v,q);
        need(x!=15 && (a.w&L[a.post]&(1u<<x)),"invalid witness");
        need(!(H&~(a.w&a.d&L[a.post])),"history outside winning post-domain");
        if(mode!=2)each(H,[&](int h){need(!(h&~x),"not subset dominated");});
        int cnt=__builtin_popcount(H);tot[0]+=cnt;
        for(int z=0;z<n;z++){
            auto b=m.a[z];if(b.pre<a.post || !(b.e&(1u<<x)))continue;
            P e=b.e&a.d;
            if((e&~a.w)&&(a.w&~e))continue;
            need(!(H&~b.e),"authorized successor loses an actual mask");
            P A=0;each(H,[&](int h){A|=1u<<(h|b.b);});
            need(!(A&FULL),"full mask before retirement");
            tot[1]+=cnt;
            if(a.post==b.pre && b.pre==b.post){
                tot[2]+=cnt;if(a.pre==a.post)tot[3]+=cnt;
            }
            int bit=mode==0?(b.b?(c.flags>>(2*b.pre+q))&1:q)
                           :(c.u[s*width+z/8]>>(z%8))&1;
            int dest=2*z+bit;
            P fresh=A&L[b.post]&~seen[dest];
            if(fresh){seen[dest]|=fresh;queue.push_back(dest);}
        }
    }
}
int main(int argc,char**argv){
    try{
        if(argc!=4)throw runtime_error("usage: verify DIR FIRST END");
        string dir=argv[1];int lo=stoi(argv[2]),hi=stoi(argv[3]),ix=0,passed=0;
        ifstream keyfile(dir+"/keys.bin",ios::binary);
        array<ifstream,3> streams;
        array<Key,3> heads{};array<bool,3> more{};
        auto advance=[&](int k){
            auto& in=streams[k];in.read((char*)heads[k].data(),24);
            if(in.gcount()==24)more[k]=true;
            else{need(in.eof() && in.gcount()==0,"partial stream key");more[k]=false;}
        };
        for(int k=0;k<3;k++){
            streams[k].open(dir+"/"+labels[k]+".bin",ios::binary);
            if(!streams[k])throw runtime_error("missing stream");
            advance(k);
        }
        Tot tot{};array<int,3> counts{};
        enumerate([&]{
            int i=ix++;if(i<lo)return true;if(i>=hi)return false;
            Key a,k=raw();readbytes(keyfile,a.data(),24);need(a==k,"key stream mismatch");
            int mode=-1;
            for(int j=0;j<3;j++)if(more[j]&&heads[j]==k){need(mode==-1,"duplicate key");mode=j;}
            need(mode!=-1,"missing certificate");
            Model m;int n=m.a.size();Cert c;c.reps.resize(n);
            auto &in=streams[mode];readbytes(in,c.reps.data(),n);
            if(mode==0){
                unsigned char f[2];readbytes(in,f,2);c.flags=f[0]+256*f[1];
            }else{
                int width=(n+7)/8;c.u.resize(2*n*width);readbytes(in,c.u.data(),c.u.size());
                if(n%8)for(int s=0;s<2*n;s++)
                    need(!(c.u[(s+1)*width-1]>>(n%8)),"edge-table padding set");
            }
            replay(m,mode,c,tot);advance(mode);counts[mode]++;passed++;return true;
        });
        need(passed==hi-lo && keyfile.peek()==EOF && !more[0]&&!more[1]&&!more[2],"incomplete range or trailing records");
        cout<<"verified ["<<lo<<","<<hi<<") classes";for(auto a:counts)cout<<" "<<a;
        cout<<" ; triples/transitions/same-post-gap/uncolored-same-gap";for(auto a:tot)cout<<" "<<a;
        cout<<endl;return 0;
    }catch(const exception&e){cerr<<e.what()<<endl;return 1;}
}
''',encoding="ascii")

(root/"search.cpp").write_text(r'''
#include "common.hpp"
#include "sat.hpp"
struct Arc{int z;P allowed;};
struct Vars{array<array<int,16>,2>X{},R{};};
int solve(const Model&m,int mode,Cert&c,const vector<vector<Arc>>&ar){
    int n=m.a.size(),id=0;bool ordinary=mode==0,dom=mode==2;
    int slots=mode==1?1:2;
    Sat sat;
    auto var=[&]{return ++id;};
    auto clause=[&](initializer_list<int> a){for(int l:a)sat.add(l);sat.add(0);};
    vector<Vars> S(n);int flag[8][2]{};
    vector<int> F(dom?2*n*n:0);
    vector<P> can;
    for(auto a:m.a)can.push_back(a.w&L[a.post]);
    for(int v=0;v<n;v++)for(int q=0;q<slots;q++){
        auto &xs=S[v].X[q];each(can[v],[&](int x){
            xs[x]=var();if(dom)S[v].R[q][x]=var();
        });
        each(can[v],[&](int x){each(can[v]&((1u<<x)-1),[&](int y){
            if(slots==2)clause({-xs[x],-xs[y]});
            else each(can[v]&((1u<<y)-1),[&](int z){clause({-xs[x],-xs[y],-xs[z]});});
        });});
        if(dom){
            int active=var();
            each(can[v],[&](int h){clause({-S[v].R[q][h],active});});
            sat.add(-active);each(can[v],[&](int x){sat.add(xs[x]);});sat.add(0);
        }
    }
    if(ordinary)for(auto &row:flag)for(auto &f:row)f=var();
    clause({dom?S[m.start].R[0][0]:S[m.start].X[0][0]});
    for(int v=0;v<n;v++)for(auto arc:ar[v]){
        int z=arc.z;auto b=m.a[z];
        if(!dom){
            each(arc.allowed,[&](int x){
                int h=x|b.b;need(h!=15,"full virtual update");
                if(!(L[b.post]&(1u<<h)))return;
                P ys=0;each(can[z],[&](int y){if(!(h&~y))ys|=1u<<y;});
                for(int q=0;q<slots;q++){
                    auto obligation=[&](int dest,int literal){
                        sat.add(-S[v].X[q][x]);if(literal)sat.add(literal);
                        each(ys,[&](int y){sat.add(S[z].X[dest][y]);});sat.add(0);
                    };
                    if(ordinary && b.b){
                        int f=flag[b.pre][q];obligation(0,f);obligation(1,-f);
                    }else obligation(q,0);
                }
            });
        }else for(int q=0;q<2;q++){
            int en=var(),f=F[(2*v+q)*n+z]=var();
            each(arc.allowed,[&](int x){clause({-S[v].X[q][x],en});});
            each(can[v],[&](int h){
                int r=S[v].R[q][h],a=h|b.b;
                if(!(b.e&(1u<<h)) || a==15)clause({-r,-en});
                else if(L[b.post]&(1u<<a)){
                    if(!(can[z]&(1u<<a)))clause({-r,-en});
                    else{
                        clause({-r,-en,f,S[z].R[0][a]});
                        clause({-r,-en,-f,S[z].R[1][a]});
                    }
                }
            });
        }
    }
    int answer=sat.solve();need(answer==10 || answer==20,"indeterminate SAT result");
    if(answer==20)return 0;
    c.reps.assign(n,255);c.flags=0;c.u.clear();
    for(int v=0;v<n;v++){
        int p[2]={15,15},count=0;
        for(int q=0;q<slots;q++)each(can[v],[&](int x){
            if(sat.on(S[v].X[q][x])){
                if(slots==2)p[q]=x;
                else{need(count<2,"wrong witness cardinality");p[count++]=x;}
            }
        });
        c.reps[v]=p[0]+16*p[1];
    }
    if(ordinary){
        for(int i=0;i<8;i++)for(int q=0;q<2;q++)if(sat.on(flag[i][q]))c.flags|=1<<(2*i+q);
    }else{
        int width=(n+7)/8;c.u.resize(2*n*width);
        for(int v=0;v<n;v++)for(int q=0;q<2;q++){
            auto setbit=[&](int z){c.u[(2*v+q)*width+z/8]|=1u<<(z%8);};
            if(q)setbit(v);
            int x=c.x(v,q);if(x==15)continue;
            for(auto arc:ar[v])if(arc.allowed&(1u<<x)){
                int z=arc.z;auto b=m.a[z];
                if(dom){if(sat.on(F[(2*v+q)*n+z]))setbit(z);}
                else if(L[b.post]&(1u<<(x|b.b))){
                    int y=c.x(z,0),a=x|b.b;
                    if(y==15 || (a&~y)){int z1=c.x(z,1);need(z1!=15 && !(a&~z1),"no fixed output");setbit(z);}
                }
            }
        }
    }
    return 1;
}
extern "C" int generate(const char*directory,int lo,int hi,double budget){
    try{
        string dir=directory;ofstream keys(dir+"/keys.bin",ios::binary);
        array<ofstream,3> out;
        for(int i=0;i<3;i++)out[i].open(dir+"/"+labels[i]+".bin",ios::binary);
        int ix=0,passed=0;array<int,3> stats{};auto begin=chrono::steady_clock::now();
        auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-begin).count();};
        enumerate([&]{
            int i=ix++;if(i<lo)return true;if(i>=hi || (passed && elapsed()>budget))return false;
            Model m;int n=m.a.size();vector<vector<Arc>> ar(n);
            for(int v=0;v<n;v++){
                auto a=m.a[v];P can=a.w&L[a.post];
                for(int z=0;z<n;z++){
                    auto b=m.a[z];P e=b.e&a.d;
                    if(z!=v && b.pre>=a.post && !((a.w&~e)&&(e&~a.w)) && (can&e))
                        ar[v].push_back({z,can&e});
                }
            }
            Cert c;int mode=0;while(mode<3 && !solve(m,mode,c,ar))mode++;
            need(mode<3,"no sufficient certificate");
            auto k=raw();writebytes(keys,k.data(),24);auto &s=out[mode];
            writebytes(s,k.data(),24);writebytes(s,c.reps.data(),n);
            if(mode==0){unsigned char f[2]={(unsigned char)c.flags,(unsigned char)(c.flags>>8)};writebytes(s,f,2);}
            else writebytes(s,c.u.data(),c.u.size());
            passed++;stats[mode]++;
            if(passed%10000==0)cout<<"generated "<<passed<<" in "<<elapsed()<<"s"<<endl;
            return true;
        });
        cout<<"generated ["<<lo<<","<<lo+passed<<") in "<<elapsed()<<"s"<<endl;return passed;
    }catch(const exception&e){cerr<<"generator: "<<e.what()<<endl;return -1;}
}
''',encoding="ascii")

api=apis[0]
init,add,solve,val,release=api
(root/"sat.hpp").write_text(f'''
extern "C" void* {init}();
extern "C" void {add}(void*,int);
extern "C" int {solve}(void*);
extern "C" int {val}(void*,int);
extern "C" void {release}(void*);
struct Sat{{
    void*p={init}();
    ~Sat(){{{release}(p);}}
    void add(int v){{{add}(p,v);}}
    int solve(){{return {solve}(p);}}
    bool on(int v){{return {val}(p,v)>0;}}
}};
'''.replace("return solve(p);","return ::solve(p);"),encoding="ascii")

(root/"FORMAT.txt").write_text("""\
The independent verifier builds without a SAT library:
  c++ -std=c++17 -O3 verify.cpp -o verify
  ./verify DIR FIRST END
[ FIRST, END ) indexes the canonical key enumeration from zero. The
full interval is [0,111869). keys.bin has 24-byte <8B8H records:
the eight 0-based colors followed by eight entry predicates. Bit H
of a predicate tests visited mask H. Order is lexicographic on word,
then on reversed entries. The three other .bin files are sorted
subsequences. Each record starts with its full 24-byte key, followed
by one packed witness byte per abstract node, low/high nibbles for
input bits 0/1, nibble 15 meaning unused. Nodes sort by gap, then
by uncolored predicate, then the following colored occurrence. For
ordinary.bin the last two bytes are LE occurrence update flags, bit
2*j+q at colored destination j; an uncolored edge preserves q. For
edges.bin and dom.bin, 2*n rows of ceil(n/8) bytes follow. Row 2*v+q
bit z (little endian) is the update for the concrete edge type v->z.

Why abstraction covers concrete games: first normalize as in Turn 4.
Each actual source mask, and each chosen witness, lies in the source
post-domain. It is in every later destination prefix domain, with
color union taking it into the destination post-domain. Projection
therefore preserves all needed successor tests, including equality of
the source winning predicate to the union/intersection of restricted
successor entries. Reverse induction in a gap gives lattice closure
on later colored entries and the terminal test. For Eve, w is contained
in every e, so every successor is comparable and contains the witness.
For Adam each e is contained in w, and their union contains the
witness, so at least one authorized concrete successor exists.
The row bit depends only on source, destination and input bit, never
the actual history. Replay includes all comparable authorized exits,
including uncolored same-gap and same-type edges; it tests full before
retiring. A retired mask omits a color no later occurrence can supply,
so even arbitrary moves and updates cannot make its play Eve-winning.
""",encoding="ascii")
cc=shutil.which("c++")
subprocess.run([cc,"-std=c++17","-O3","verify.cpp","-o","verify"],cwd=root,check=True)
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","search.cpp",libpath,"-o","search.so"],
               cwd=root,check=True)
native=CDLL(str(root/"search.so"))
native.generate.argtypes=[c_char_p,c_int,c_int,c_double]
native.generate.restype=c_int
start=time.monotonic()
n=native.generate(os.fsencode(root),0,111869,235.0)
if n<0:
    raise RuntimeError("generator isolated failing key above")
print("Generation rate:",round(n/(time.monotonic()-start),1),"keys/s",flush=True)
subprocess.run([str(root/"verify"),str(root),"0",str(n)],check=True)
manifest={"first":0,"end":n,"backend":init,"sha256":{}}
for p in sorted(root.glob("*.bin")):
    with p.open("rb") as f:
        manifest["sha256"][p.name]=__import__("hashlib").file_digest(f,"sha256").hexdigest()
    print(p.name,p.stat().st_size,manifest["sha256"][p.name])
(root/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
if n==111869:
    assert manifest["sha256"]["keys.bin"]=="a8eae1dbf52eabc856bce3be1771edd3b163874b3809e51140b33a1934ad2308"
print("Unverified suffix length:",111869-n,flush=True)
```
