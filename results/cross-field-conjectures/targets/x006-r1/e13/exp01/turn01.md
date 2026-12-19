```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="tprop4_twoexc_"))
print("WORK", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
const U H=0x8000800080008000ULL, H2=0x0000000080008000ULL;
const int grid[4]={0,1,2,5};
const int mag[4]={0,1,2,5};
struct Key { U p[4]={}, b=0; };
struct Row { int d=0,r=0,b=0; };
struct State { array<Row,4> a{}; Key k; };
U lane(int x,int i) {
    if(x<0 || x>=32768) throw runtime_error("packed lane out of range");
    return U(x)<<(16*i);
}
void encode(State& s) {
    s.k=Key{};
    for(int i=0;i<4;i++){
        Row v=s.a[i];
        s.k.b |= lane(v.b,i);
        for(int j=0;j<4;j++)
            s.k.p[j] |= lane(16384+v.d-(4-v.b)*max(v.r,grid[j]),i);
    }
}
bool le(U x,U y,U mask=H) { return (((y|H)-x)&mask)==mask; }
bool dom(const Key& x,const Key& y,bool last) {
    const U hi=last?H2:H;
    return (last||le(x.b,y.b)) && le(x.p[0],y.p[0]) &&
        le(x.p[3],y.p[3],hi) && le(x.p[1],y.p[1]) && le(x.p[2],y.p[2],hi);
}
U lane_min(U x,U y) {
    U pick=((((y|H)-x)&H)>>15)*65535;
    return (x&pick)|(y&~pick);
}
using F=vector<State>;
Key lower(const F& f){
    if(f.empty()) throw runtime_error("lower of empty frontier");
    Key k=f[0].k;
    for(size_t h=1;h<f.size();h++){
        const Key& t=f[h].k;
        k.b=lane_min(k.b,t.b);
        for(int j=0;j<4;j++) k.p[j]=lane_min(k.p[j],t.p[j]);
    }
    return k;
}
bool covers(const F& s,const Key& a,const F& t,const Key& b,bool last){
    if(!dom(a,b,last)) return false;
    for(const State& y:t){
        bool found=false;
        for(const State& x:s) if(dom(x.k,y.k,last)){found=true;break;}
        if(!found) return false;
    }
    return true;
}
F minimize(const F& s,bool last){
    F f; f.reserve(s.size());
    for(const State& x:s){
        bool obsolete=false;
        for(auto& y:f) if(dom(y.k,x.k,last)){obsolete=true;break;}
        if(obsolete) continue;
        f.erase(remove_if(f.begin(),f.end(),[&](const State& y){return dom(x.k,y.k,last);}),f.end());
        f.push_back(x);
    }
    sort(f.begin(),f.end(),[](auto& x,auto& y){return x.k.p[0]<y.k.p[0];});
    return f;
}
// IDs 0..15: positive ordinary; 16..31: negative ordinary;
// within each sign use lexicographic (x,y). 32,33: exceptional +,-.
F step(const F& f,int id){
    const bool exc=id>=32;
    const int sign=(exc?(id==32):(id<16))?1:-1;
    const int v[4]={mag[(id%16)/4],mag[id%4],1,1};
    F out; out.reserve(4*f.size());
    for(auto& s:f) for(int owner=0;owner<4;owner++){
        State t=s; bool fair=true;
        for(int i=0;i<4;i++){
            int z=sign*(i==owner?-3:1);
            Row& a=t.a[i];
            if(exc) a.b+=max(z,0);
            else {a.d+=z*v[i]; if(z>0)a.r=max(a.r,v[i]);}
            if(a.b>4 || a.d>(4-a.b)*a.r){fair=false;break;}
        }
        if(fair){encode(t);out.push_back(t);}
    }
    return out;
}
struct Ref {string w; F f; Key low; bool active=true;};
struct Bank {
    vector<Ref> a;
    size_t active=0, peak=0, covered=0, external=0, retired=0, edges=0;
};
using Clock=chrono::steady_clock;
auto start_time=Clock::now();
int limit_s;
double elapsed(){return chrono::duration<double>(Clock::now()-start_time).count();}
string show(const string& w){
    string s="[";
    for(unsigned char c:w){if(s.size()>1)s+=",";s+=to_string(c-'A');}
    return s+"]";
}
bool accept(Bank& bank,const vector<const Bank*>& donors,F f,const string& w,bool last){
    bank.edges++;
    if(f.empty()){
        cout<<"EMPTY UNIFORM word="<<show(w)<<" last="<<last<<endl;
        ofstream("uniform_empty.txt")<<w<<"\n";
        exit(0);
    }
    Key low=lower(f);
    for(auto b:donors) for(auto& t:b->a)
        if(t.active && covers(f,low,t.f,t.low,last)){bank.external++;return false;}
    for(auto& t:bank.a)
        if(t.active && covers(f,low,t.f,t.low,last)){bank.covered++;return false;}
    f=minimize(f,last);
    for(auto& t:bank.a) if(t.active && covers(t.f,t.low,f,low,last)){
        t.active=false;bank.active--;bank.retired++;
    }
    bank.peak=max(bank.peak,f.size());
    bank.a.push_back({w,move(f),low,true});
    bank.active++;
    return true;
}
void status(const string& name,const Bank& b,size_t at){
    cout<<name<<" queue_at="<<at<<" added="<<b.a.size()<<" active="<<b.active
        <<" edges="<<b.edges<<" covered="<<b.covered<<" external="<<b.external
        <<" retired="<<b.retired<<" max_frontier="<<b.peak<<" sec="<<int(elapsed())<<endl;
}
void save(const string& name,const Bank& b){
    ofstream f(name+".words");
    for(auto& s:b.a)if(s.active)f<<s.w<<"\n";
}
void checktime(const string& name,const Bank& b,size_t at){
    if(elapsed()>limit_s){status("CUTOFF "+name,b,at);save(name+"_partial",b);exit(0);}
}
void close_bank(Bank& bank,const vector<const Bank*>& donors,bool last,const string& name){
    double next=elapsed()+25;
    for(size_t i=0;i<bank.a.size();i++){
        if(!bank.a[i].active) continue;
        string w=bank.a[i].w;
        for(int id=0;id<32;id++){
            if(!bank.a[i].active) break;
            auto f=step(bank.a[i].f,id);
            accept(bank,donors,move(f),w+char('A'+id),last);
            checktime(name,bank,i);
        }
        if(elapsed()>next){status(name,bank,i);next=elapsed()+25;}
    }
    status("CLOSED "+name,bank,bank.a.size());
    save(name,bank);
}
void insert_exc(const Bank& prev,int id,Bank& b,const vector<const Bank*>& donors,bool last,const string& name){
    for(auto& t:prev.a) if(t.active){
        accept(b,donors,step(t.f,id),t.w+char('A'+id),last);
        checktime(name,b,0);
    }
    status("SEEDED "+name,b,0);
}
F replay(const string& w,bool final_metric=false){
    State z;encode(z);F f={z};
    int exc=0;
    for(unsigned char c:w){
        int id=c-'A';exc+=(id>=32);
        f=minimize(step(f,id),final_metric&&exc==2);
    }
    return f;
}
bool load(const string& name,Bank& b){
    ifstream f(name+".words"); if(!f) return false;
    string w; while(getline(f,w)){
        auto s=replay(w);Key k=lower(s);
        b.a.push_back({w,move(s),k,true}); b.active++;
    }
    cout<<"LOADED "<<name<<" active="<<b.active<<endl;return true;
}
#ifndef NO_MAIN
int main(int argc,char** argv){
    int c=argc>1?atoi(argv[1]):33, e=argc>2?atoi(argv[2]):32;
    limit_s=argc>3?atoi(argv[3]):225;
    string one="one"+to_string(c), two=one+"_"+to_string(e);
    Bank z,o,t;
    if(!load("zero",z)){
        accept(z,{},replay(""),"",false);
        close_bank(z,{},false,"zero");
    }
    if(!load(one,o)){
        insert_exc(z,c,o,{},false,one);
        close_bank(o,{},false,one);
    }
    // With no further exceptions, k>1 is unnecessary in a pool row,
    // but no such restriction was used to insert either exception.
    vector<const Bank*> donors={&z,&o};
    insert_exc(o,e,t,donors,true,two);
    close_bank(t,donors,true,two);
}
#endif
'''
(work / "core.cpp").write_text(src)
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler:
    subprocess.run([compiler, "-std=c++17", "-O3", "core.cpp", "-o", "close"], cwd=work, check=True)
    subprocess.run(["./close", "33", "32", "235"], cwd=work, check=True, timeout=260)
else:
    print("NO C++ COMPILER; use numpy implementation next.")
```
