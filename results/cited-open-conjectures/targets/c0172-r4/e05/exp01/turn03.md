```python
from itertools import permutations, product, combinations
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Generate the single-state transfer relations afresh; no previous files needed.
perms = list(permutations(range(4)))
tables = {p: tuple(sum(1 << p[i] for i in range(4) if x >> i & 1)
                   for x in range(16)) for p in perms}
@lru_cache(None)
def renamings(c):
    k = tuple(dict.fromkeys(c))
    a = tuple(k.index(x) for x in c)
    return a, [tables[p] for p in perms if tuple(p[x] for x in c) == a]

S = {3: [], 4: []}
ids = {3: {}, 4: {}}
def state(c, m):
    a, maps = renamings(tuple(c))
    m = tuple(15 if x.bit_count() >= 3 else x for x in m)
    key = a, min(tuple(T[x] for x in m) for T in maps)
    n = len(c)
    if key not in ids[n]:
        ids[n][key] = len(S[n])
        S[n].append(key)
    return ids[n][key]

def seed(mark):
    q = 0
    for c in product(range(4), repeat=3):
        if mark and len(set(c)) != 3: continue
        h = (1 << (6-sum(c))) if mark else 0
        q |= 1 << state(c, [h | (1 << c[i-1]) | (1 << c[(i+1)%3]) for i in range(3)])
    return q

def orders(n):
    return [tuple((i+t*j)%n for j in range(n)) for t in (1,-1) for i in range(n)]
def moves(n):
    return [(l,f) for l in (n-2,n-1) for f in range(1<<l)]

@lru_cache(None)
def sym(n,j,o):
    c,m = S[n][j]
    return 1 << state(tuple(c[i] for i in o), [m[i] for i in o])

@lru_cache(None)
def step(n,j,l,f):
    c,m = S[n][j]
    q = 0
    for z in range(4):
        u = list(m)
        h = 0
        for i in range(l+1):
            u[i] |= 1<<z
            h |= 1<<c[i]
        for i in range(l):
            if f>>i & 1:
                a,b = c[i:i+2]
                if len({a,b,z}) != 3: break
                H = 1 << (6-a-b-z)
                u[i] |= H
                u[i+1] |= H
                h |= H
        else:
            if all(u[i].bit_count() >= 3 for i in range(1,l)):
                q |= 1 << state((c[0],z)+c[l:], (u[0],h)+tuple(u[l:]))
    return q

seeds = [seed(i) for i in (0,1)]
pos = {3:0,4:0}
while any(pos[n] < len(S[n]) for n in (3,4)):
    for n in (3,4):
        while pos[n] < len(S[n]):
            j = pos[n]
            for o in orders(n): sym(n,j,o)
            for l,f in moves(n): step(n,j,l,f)
            pos[n] += 1
N = {n:len(S[n]) for n in S}
W = {n:(N[n]+63)//64 for n in S}
print("Single-state universe:", N, flush=True)

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <sys/resource.h>
#include "size.h"
using namespace std;
using U=uint64_t;
using I=uint32_t;
template<int w> using Mask=array<U,w>;
FILE* input;
template<int w> Mask<w> readmask(){
    Mask<w> a;
    if(fread(a.data(),8,w,input)!=w) throw runtime_error("truncated input");
    return a;
}
template<int wi,int wo> struct LUT{
    int blocks;
    vector<Mask<wo>> t;
    void init(int N){
        blocks=(N+7)/8; t.resize(256*blocks);
        for(int b=0;b<blocks;b++){
            Mask<wo> u[8]{};
            for(int j=0;j<8 && 8*b+j<N;j++) u[j]=readmask<wo>();
            for(int k=1;k<256;k++) for(int w=0;w<wo;w++)
                t[256*b+k][w]=t[256*b+(k&(k-1))][w]|u[__builtin_ctz(k)][w];
        }
    }
    Mask<wo> apply(const Mask<wi>& a) const {
        Mask<wo> q{};
        auto p=reinterpret_cast<const unsigned char*>(a.data());
        for(int b=0;b<blocks;b++) if(p[b]){
            const auto &u=t[256*b+p[b]];
            for(int w=0;w<wo;w++) q[w]|=u[w];
        }
        return q;
    }
};
struct Node {Mask<(W4>W3?W4:W3)> p{}; int parent; unsigned char n,d,i,l,f;};
deque<Node> nodes;
template<int n,int w> struct Machine{
    LUT<w,w> sy[2*n];
    LUT<w,W4> to4[1<<(n-2)];
    LUT<w,W3> to3[1<<(n-1)];
    Mask<w> accept[1<<n];
    unsigned rot[2*n][1<<n];
    vector<U> slots=vector<U>(1024);
    size_t used=0, representatives=0;
    int leastgood=100000;
    void init(int N){
        for(int d=0;d<1<<n;d++) accept[d]=readmask<w>();
        for(int o=0;o<2*n;o++) {
            for(int d=0;d<1<<n;d++){
                unsigned e=0;
                for(int j=0;j<n;j++)
                    e|=((d>>((o%n+(o<n?j:n-j))%n))&1)<<j;
                rot[o][d]=e;
            }
            sy[o].init(N);
        }
        for(auto& op:to4) op.init(N);
        for(auto& op:to3) op.init(N);
    }
    bool insert(const Mask<w>& p,unsigned d,I ref){
        U h=d+1;
        for(U x:p){h^=x;h*=0x9e3779b185ebca87ULL;h^=h>>29;}
        I hash=I(h^(h>>32));
        size_t k=hash&(slots.size()-1);
        while(U s=slots[k]){
            if(I(s>>32)==hash){
                I r=I(s); auto &e=nodes[(r>>3)-1]; int o=r&7;
                if(rot[o][e.d]==d){
                    if(!o){
                        if(equal(p.begin(),p.end(),e.p.begin())) return false;
                    }else{
                        Mask<w> a;copy_n(e.p.begin(),w,a.begin());
                        if(sy[o].apply(a)==p) return false;
                    }
                }
            }
            k=(k+1)&(slots.size()-1);
        }
        slots[k]=(U(hash)<<32)|ref;
        if(++used*10>slots.size()*7){
            vector<U> bigger(2*slots.size());
            for(U s:slots) if(s){
                size_t j=(s>>32)&(bigger.size()-1);
                while(bigger[j]) j=(j+1)&(bigger.size()-1);
                bigger[j]=s;
            }
            slots.swap(bigger);
        }
        return true;
    }
};
Machine<3,W3> m3;
Machine<4,W4> m4;
long long trials=0;
void failure(int id){
    vector<Node> a;
    while(id>=0){a.push_back(nodes[id]);id=nodes[id].parent;}
    reverse(a.begin(),a.end());
    cout<<"FAIL "<<int(a[0].f);
    for(size_t j=1;j<a.size();j++)
        cout<<" "<<int(a[j].i)<<" "<<int(a[j].l)<<" "<<int(a[j].f);
    cout<<endl; exit(2);
}
template<int n,int w> void discover(Machine<n,w>& m,const Mask<w>& p,
                                     unsigned d,int parent,int i,int l,int f){
    I ref=I((nodes.size()+1)*8);
    if(!m.insert(p,d,ref)) return;
    Node e{}; copy(p.begin(),p.end(),e.p.begin());e.n=n;e.d=d;
    e.parent=parent;e.i=i;e.l=l;e.f=f;nodes.push_back(e);
    ++m.representatives;
    int good=0;
    for(int j=0;j<w;j++) good+=__builtin_popcountll(p[j]&m.accept[d][j]);
    if(!good) failure(nodes.size()-1);
    m.leastgood=min(m.leastgood,good);
    for(int o=1;o<2*n;o++) m.insert(m.sy[o].apply(p),m.rot[o][d],ref+o);
}
template<int n,int w> void expand(Machine<n,w>& m,int id){
    const Node e=nodes[id]; Mask<w> orig;copy_n(e.p.begin(),w,orig.begin());
    for(int i=0;i<n;i++){
        auto a=i?m.sy[i].apply(orig):orig;
        unsigned d=m.rot[i][e.d];
        for(int f=0;f<1<<(n-2);f++){
            constexpr int l=n-2;
            unsigned h=((d>>(l+1))<<3) | ((l==1 && f==0)?2U:0U);
            trials++; discover<4,W4>(m4,m.to4[f].apply(a),h,id,i,l,f);
        }
        for(int f=0;f<1<<(n-1);f++){
            constexpr int l=n-1;
            trials++; discover<3,W3>(m3,m.to3[f].apply(a),0,id,i,l,f);
        }
    }
}
int main(){
    input=fopen("ops.bin","rb"); if(!input) return 1;
    auto s0=readmask<W3>(),s1=readmask<W3>();
    m3.init(N3);m4.init(N4);assert(fgetc(input)==EOF);fclose(input);
    discover<3,W3>(m3,s0,7,-1,0,0,0);discover<3,W3>(m3,s1,0,-1,0,0,1);
    size_t begin=0,end=nodes.size();
    auto start=chrono::steady_clock::now();
    for(int depth=1;begin<end;depth++){
        for(size_t j=begin;j<end;j++){
            if(nodes[j].n==3) expand<3,W3>(m3,j); else expand<4,W4>(m4,j);
            if((j&2047)==0){
                struct rusage r{};getrusage(RUSAGE_SELF,&r);
                double t=chrono::duration<double>(chrono::steady_clock::now()-start).count();
                if(r.ru_maxrss>560000 || t>228){
                    cout<<"PARTIAL depth "<<depth<<" processed "<<j+1<<" totals "
                        <<m3.representatives<<"+"<<m4.representatives
                        <<" trials "<<trials<<" KiB "<<r.ru_maxrss<<endl;return 3;
                }
            }
        }
        cout<<"depth "<<depth<<" fresh "<<nodes.size()-end<<" totals "
            <<m3.representatives<<"+"<<m4.representatives<<" oriented "<<m3.used<<"+"<<m4.used
            <<" trials "<<trials<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        const int check[]={0,6,18,68,241,777,1959,3996};
        if(depth<=7) assert(nodes.size()-end==size_t(check[depth]));
        begin=end;end=nodes.size();
    }
    assert(trials==18LL*m3.representatives+48LL*m4.representatives);
    cout<<"CLOSED; min simultaneous accepting state orbits by boundary "
        <<m3.leastgood<<" "<<m4.leastgood<<endl;
}
'''

def verify_failure(vals):
    from pysat.solvers import Solver
    mark, *moves = vals
    b = [0,1,2]
    faces = []
    nxt = 3
    def add(a,b,c,marked):
        nonlocal nxt
        if marked:
            h = nxt
            nxt += 1
            faces.extend([(a,b,h),(b,c,h),(c,a,h)])
        else:
            faces.append((a,b,c))
    add(*b,mark)
    for k in range(0,len(moves),3):
        i,l,f = moves[k:k+3]
        b = b[i:]+b[:i]
        z = nxt
        nxt += 1
        for j in range(l): add(b[j], b[j+1], z, f>>j & 1)
        b = [b[0],z]+b[l:]
    adj = [set() for _ in range(nxt)]
    for face in faces:
        for x,y in combinations(face,2): adj[x].add(y);adj[y].add(x)
    print("Expanded bounded faces:",faces,"outer:",b)
    var = lambda v,c: 1+4*v+c
    cnf = []
    for v,A in enumerate(adj):
        cnf.append([var(v,c) for c in range(4)])
        cnf.extend([[-var(v,c),-var(v,e)] for c,e in combinations(range(4),2)])
        for F in combinations(range(4),min(len(A),3)-1):
            cnf.append([var(u,c) for u in sorted(A) for c in range(4) if c not in F])
    with Solver(name='g3', bootstrap_with=cnf) as s:
        print("Independent expanded-graph SAT:",s.solve(),flush=True)

with TemporaryDirectory(prefix="quadfan_",dir=".") as name:
    w = Path(name).resolve()
    with (w/"ops.bin").open("wb") as file:
        def emit(n,x): file.write(x.to_bytes(8*W[n],"little"))
        for p in seeds: emit(3,p)
        for n in (3,4):
            for d in range(1<<n):
                emit(n,sum(1<<j for j,(c,m) in enumerate(S[n])
                           if all(x.bit_count() >= 3-(d>>i&1) for i,x in enumerate(m))))
            for o in orders(n):
                for j in range(N[n]): emit(n,sym(n,j,o))
            for l,f in moves(n):
                for j in range(N[n]): emit(n+2-l,step(n,j,l,f))
    (w/"size.h").write_text(f"constexpr int N3={N[3]},N4={N[4]},W3={W[3]},W4={W[4]};\n")
    (w/"fast.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","fast.cpp","-o","fast"],
                   cwd=w,check=True)
    p = subprocess.Popen(["./fast"],cwd=w,stdout=subprocess.PIPE,text=True)
    fail = None
    for line in p.stdout:
        print(line,end="",flush=True)
        if line.startswith("FAIL "): fail = list(map(int,line.split()[1:]))
    rc = p.wait()
    print("return",rc,flush=True)
    if fail is not None: verify_failure(fail)
```
