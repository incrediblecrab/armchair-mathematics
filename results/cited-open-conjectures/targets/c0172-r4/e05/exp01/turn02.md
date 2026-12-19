```python
from pathlib import Path
import sys, subprocess, time, struct
from tempfile import NamedTemporaryFile

work = Path("/home/runner/work/_temp/w/quadfan_pb3xo5pr")
sys.path.insert(0, str(work))
from fan import Engine, orders, bits
E = Engine(cap=True)
seeds = [E.seed(i) for i in range(2)]
def moves(n):
    return [(l,f) for l in range(1,n) if n+2-l <= 4 for f in range(1<<l)]
pos = {3:0,4:0}
while any(pos[n] < len(E.S[n]) for n in (3,4)):
    for n in (3,4):
        while pos[n] < len(E.S[n]):
            j = pos[n]
            for o in orders(n): E.sym(n,j,o)
            for l,f in moves(n): E.stepstate(n,j,l,f)
            pos[n] += 1
N = {n:len(E.S[n]) for n in (3,4)}
W = {n:(N[n]+63)//64 for n in N}
print("Single-state universe:", N, flush=True)
with (work/"ops.bin").open("wb") as file:
    def emit(n,x): file.write(x.to_bytes(8*W[n],"little"))
    for d,p in seeds: emit(3,p)
    for n in (3,4):
        for d in range(1<<n):
            emit(n,sum(1<<j for j,(c,m) in enumerate(E.S[n])
                       if all(x.bit_count() >= 3-(d>>i&1) for i,x in enumerate(m))))
        for o in orders(n):
            for j in range(N[n]): emit(n,E.sym(n,j,o))
        for l,f in moves(n):
            for j in range(N[n]): emit(n+2-l,E.stepstate(n,j,l,f))
(work/"size.h").write_text(f"constexpr int N3={N[3]},N4={N[4]},W3={W[3]},W4={W[4]};\n")
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
#include <sys/resource.h>
#include "size.h"
using namespace std;
using U=uint64_t;
template<int W> using Mask=array<U,W>;
FILE* input;
template<int W> Mask<W> readmask(){
    Mask<W> a;
    if(fread(a.data(),sizeof(U),W,input)!=W) throw runtime_error("truncated ops");
    return a;
}
template<int I,int O> struct LUT{
    int blocks;
    vector<Mask<O>> t;
    void init(int N){
        blocks=(N+7)/8;
        t.resize(256*blocks);
        for(int b=0;b<blocks;b++){
            Mask<O> u[8]{};
            for(int j=0;j<8 && 8*b+j<N;j++) u[j]=readmask<O>();
            for(int k=1;k<256;k++) for(int w=0;w<O;w++)
                t[256*b+k][w]=t[256*b+(k&(k-1))][w]|u[__builtin_ctz(k)][w];
        }
    }
    Mask<O> apply(const Mask<I>& a) const {
        Mask<O> q{};
        auto p=reinterpret_cast<const unsigned char*>(a.data());
        for(int b=0;b<blocks;b++) if(p[b]){
            auto &u=t[256*b+p[b]];
            for(int w=0;w<O;w++) q[w]|=u[w];
        }
        return q;
    }
};
template<int W> struct Key {
    Mask<W> a; unsigned d;
    bool operator==(const Key& k) const {return d==k.d && a==k.a;}
};
template<int W> struct Hash{
    size_t operator()(const Key<W>& k)const {
        U x=k.d+1;
        for(U v:k.a) {x^=v; x*=0x9e3779b185ebca87ULL; x^=x>>29;}
        return x;
    }
};
template<int n,int W> struct Machine{
    LUT<W,W> sy[2*n];
    LUT<W,W4> to4[1<<(n-2)];
    LUT<W,W3> to3[1<<(n-1)];
    Mask<W> accept[1<<n];
    unsigned rot[2*n][1<<n];
    unordered_set<Key<W>,Hash<W>> known;
    void init(int N){
        for(int d=0;d<1<<n;d++) accept[d]=readmask<W>();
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
};
Machine<3,W3> m3;
Machine<4,W4> m4;
struct Node {Mask<W4> a{}; unsigned d; int n, parent, i, l, f;};
vector<Node> nodes;
long long trials=0;
int num3=0,num4=0;
void trace(int id){
    vector<Node> a;
    while(id>=0){a.push_back(nodes[id]);id=nodes[id].parent;}
    reverse(a.begin(),a.end());
    cout<<"FAIL seed "<<a[0].f<<" followed by (rotation, length, face mask):";
    for(size_t j=1;j<a.size();j++) cout<<" ("<<a[j].i<<","<<a[j].l<<","<<a[j].f<<")";
    cout<<endl; exit(2);
}
template<int n,int W> void discover(Machine<n,W>& m,const Mask<W>& a,
                                      unsigned d,int parent,int i,int l,int f){
    if(!m.known.insert({a,d}).second) return;
    Node e{}; copy(a.begin(),a.end(),e.a.begin()); e.d=d; e.n=n;
    e.parent=parent;e.i=i;e.l=l;e.f=f; nodes.push_back(e);
    (n==3?num3:num4)++;
    bool ok=false;
    for(int w=0;w<W;w++) if(a[w]&m.accept[d][w]) ok=true;
    if(!ok) trace(nodes.size()-1);
    for(int o=1;o<2*n;o++) m.known.insert({m.sy[o].apply(a),m.rot[o][d]});
}
template<int n,int W> void expand(Machine<n,W>& m,int id){
    const Node e=nodes[id];
    Mask<W> orig; copy_n(e.a.begin(),W,orig.begin());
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
int main(int argc,char** argv){
    input=fopen("ops.bin","rb"); if(!input) return 1;
    auto s0=readmask<W3>(),s1=readmask<W3>(); m3.init(N3); m4.init(N4);
    assert(fgetc(input)==EOF); fclose(input);
    discover<3,W3>(m3,s0,7,-1,0,0,0);discover<3,W3>(m3,s1,0,-1,0,0,1);
    size_t begin=0,end=nodes.size();
    auto start=chrono::steady_clock::now();
    for(int depth=1;begin<end;depth++){
        for(size_t j=begin;j<end;j++){
            if(nodes[j].n==3) expand<3,W3>(m3,j); else expand<4,W4>(m4,j);
            if((j&2047)==0){
                struct rusage r{};getrusage(RUSAGE_SELF,&r);
                if(r.ru_maxrss>atoll(argv[1])){
                    cout<<"Memory stop at depth "<<depth<<", processed "<<j+1
                        <<", discovered "<<num3<<"+"<<num4<<", trials "<<trials<<endl;return 3;
                }
            }
        }
        auto t=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        cout<<"depth "<<depth<<" fresh "<<nodes.size()-end<<" totals "<<num3<<"+"<<num4
            <<" oriented "<<m3.known.size()<<"+"<<m4.known.size()
            <<" trials "<<trials<<" seconds "<<t<<endl;
        begin=end;end=nodes.size();
    }
    cout<<"CLOSED"<<endl;
}
'''
(work/"fast.cpp").write_text(cpp)
build=subprocess.run(["g++","-std=c++17","-O3","-march=native","fast.cpp","-o","fast"],cwd=work,capture_output=True,text=True)
if build.returncode: print(build.stderr[:5000])
else:
    try:
        r=subprocess.run(["./fast","650000"],cwd=work,timeout=245)
        print("return",r.returncode)
    except subprocess.TimeoutExpired: print("Time stop")
```
