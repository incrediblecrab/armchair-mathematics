```python
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
const U H=0x8000800080008000ULL, L=0x80008000ULL;
const int K[]={0,1,2,5}, SHIFT=1<<24;
int first,second,limitsec;
auto start=chrono::steady_clock::now();
int sec(){return chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-start).count();}
struct Row{int d=0,r=0,b=0;};
struct Key{U p[4]={},b=0;};
struct S{array<Row,4> a{}; Key k;};
using F=vector<S>;
void ck(bool t){if(!t)throw runtime_error("certificate error");}
int p(Row a,int k){return a.d-(4-a.b)*max(a.r,k);}
void enc(S& s){
    s.k=Key{};
    for(int i=0;i<4;i++){
        Row a=s.a[i]; s.k.b|=U(a.b)<<(16*i);
        for(int j=0;j<4;j++){
            int v=16384+p(a,K[j]); ck(v>=0&&v<32768);
            s.k.p[j]|=U(v)<<(16*i);
        }
    }
}
bool le(U x,U y,U mask=H){return (((y|H)-x)&mask)==mask;}
bool dom(const Key& x,const Key& y,bool last){
    U m=last?L:H;
    return le(x.p[0],y.p[0])&&le(x.p[1],y.p[1])&&le(x.p[3],y.p[3],m)
        &&le(x.p[2],y.p[2],m)&&(last||le(x.b,y.b));
}
U vmin(U x,U y){U m=((((y|H)-x)&H)>>15)*65535;return (x&m)|(y&~m);}
Key low(const F& f){
    ck(!f.empty());Key k=f.front().k;
    for(const S& s:f){
        k.b=vmin(k.b,s.k.b);
        for(int j=0;j<4;j++) k.p[j]=vmin(k.p[j],s.k.p[j]);
    }return k;
}
bool covers(const F& f,const Key& k,const F& g,const Key& l,bool last){
    if(!dom(k,l,last))return false;
    for(auto& y:g){
        bool ok=false;
        for(auto& x:f)if(dom(x.k,y.k,last)){ok=true;break;}
        if(!ok)return false;
    }return true;
}
F reduce(const F& raw,bool last){
    F f;f.reserve(raw.size());
    for(const S& x:raw){
        bool skip=false;
        for(const S& y:f)if(dom(y.k,x.k,last)){skip=true;break;}
        if(skip)continue;
        f.erase(remove_if(f.begin(),f.end(),[&](const S& y){return dom(x.k,y.k,last);}),f.end());
        f.push_back(x);
    }
    sort(f.begin(),f.end(),[](auto& x,auto& y){return x.k.p[0]<y.k.p[0];});
    return f;
}
F step(const F& f,int id){
    bool exc=id>=32;int sign=(id<16||id==32)?1:-1;
    int v[]={K[id%16/4],K[id%4],1,1};
    F out;out.reserve(4*f.size());
    for(const S& s:f)for(int owner=0;owner<4;owner++){
        S t=s; bool ok=true;
        for(int i=0;i<4;i++){
            int z=sign*(i==owner?-3:1);
            Row& a=t.a[i];
            if(exc)a.b+=max(z,0);
            else {a.d+=z*v[i];if(z>0)a.r=max(a.r,v[i]);}
            if(a.b>4||p(a,0)>0){ok=false;break;}
        }
        if(ok){enc(t);out.push_back(t);}
    }return out;
}
struct Ref{
    F f;Key l;string w;int ret=-1;array<int,33> go{};
    Ref(F g,Key k,string s):f(move(g)),l(k),w(move(s)){go.fill(-1);}
};
vector<Ref> bank[3];
int64_t calls[3]={},live[3]={};
Ref& ref(int h){ck(h>=0);return bank[h/SHIFT].at(h%SHIFT);}
int resolve(int h){while(ref(h).ret!=-1)h=ref(h).ret;return h;}
void status(const char* msg,int b,int i){
    cout<<msg<<" phase="<<b<<" at="<<i<<" added="<<bank[b].size()
        <<" live="<<live[b]<<" calls="<<calls[b]<<" sec="<<sec()<<endl;
}
void clockcheck(int b,int i){
    if(sec()>=limitsec){status("INCOMPLETE",b,i);exit(0);}
}
int put(int b,F f,string w){
    calls[b]++;bool last=b==2;
    if(f.empty()){
        cout<<"UNIFORM_EMPTY";
        for(unsigned char c:w)cout<<" "<<int(c);
        cout<<endl;exit(0);
    }
    Key l=low(f);
    for(int t=last?0:b;t<=b;t++)for(size_t j=0;j<bank[t].size();j++){
        auto& y=bank[t][j];
        if(y.ret==-1&&covers(f,l,y.f,y.l,last))return t*SHIFT+j;
    }
    f=reduce(f,last);int h=b*SHIFT+bank[b].size();ck(bank[b].size()<SHIFT);
    for(auto& y:bank[b])if(y.ret==-1&&covers(y.f,y.l,f,l,last)){
        y.ret=h;live[b]--;
    }
    bank[b].emplace_back(move(f),l,move(w));live[b]++;
    return h;
}
void build(int b){
    int lastprint=sec();
    if(b)for(size_t i=0;i<bank[b-1].size();i++){
        auto& r=bank[b-1][i];if(r.ret!=-1)continue;
        int ex=b==1?first:second;
        r.go[32]=put(b,step(r.f,ex),r.w+char(ex));
        clockcheck(b,i);
    }
    for(size_t i=0;i<bank[b].size();i++){
        for(int c=0;c<32;c++){
            if(bank[b][i].ret!=-1)break;
            string w=bank[b][i].w+char(c);
            F f=step(bank[b][i].f,c);
            int h=put(b,move(f),move(w));bank[b][i].go[c]=h;
            clockcheck(b,i);
        }
        if(sec()-lastprint>=30){status("BUILD",b,i);lastprint=sec();}
    }
    status("CLOSED",b,bank[b].size());
}
ofstream cert;
void emit(int a){uint32_t x=uint32_t(a);for(int j=0;j<4;j++)cert.put(char((x>>(8*j))&255));}
// Reconstruct successors independently using signed utility, not packed-key updates.
F successors(const F& f,int id,vector<int>& codes){
    F out;int sg=(id==32||id<16)?1:-1;
    for(int j=0;j<int(f.size());j++)for(int o=0;o<4;o++){
        S x=f[j];bool fair=true;
        for(int i=0;i<4;i++){
            auto& a=x.a[i];bool eligible=(sg>0)!=(i==o);
            if(id>=32){if(eligible)a.b+=sg>0?1:3;}
            else{
                int u=sg*(i==0?K[(id/4)%4]:i==1?K[id%4]:1);
                a.d+=u-4*(o==i?u:0);
                if(eligible)a.r=max(a.r,abs(u));
            }
            if(a.b>4||a.d+a.b*a.r>4*a.r)fair=false;
        }
        if(fair){enc(x);out.push_back(x);codes.push_back(4*j+o);}
    }return out;
}
bool scalar(const S& x,const S& y,bool last){
    for(int i=0;i<4;i++){
        auto a=x.a[i],b=y.a[i];
        if(!last&&a.b>b.b)return false;
        for(int k:K){
            if(last&&i>=2&&k>1)continue;
            int ra=max(k,a.r),rb=max(k,b.r);
            if(a.d+a.b*ra-4*ra>b.d+b.b*rb-4*rb)return false;
        }
    }return true;
}
pair<int64_t,int64_t> verify(int b,int exception){
    int64_t edges=0,witnesses=0;
    for(size_t i=0;i<bank[b].size();i++){
        auto& r=bank[b][i];if(r.ret!=-1)continue;
        for(int c=exception?32:0;c<(exception?33:32);c++){
            int id=c!=32?c:b==0?first:second;
            bool last=b+exception==2;
            int h=resolve(r.go[c]);auto& t=ref(h);
            ck(!t.f.empty()&&(last||h/SHIFT==b+exception));
            vector<int> codes;F f=successors(r.f,id,codes);
            emit(b*SHIFT+i);emit(id);emit(h);emit(t.f.size());edges++;
            for(auto& y:t.f){
                size_t j=0;while(j<f.size()&&!dom(f[j].k,y.k,last))j++;
                ck(j<f.size()&&scalar(f[j],y,last));emit(codes[j]);witnesses++;
            }
        }
        clockcheck(b,i);
    }
    cout<<"VERIFIED phase="<<b<<" exceptional_edge="<<exception<<" edges="<<edges
        <<" state_witnesses="<<witnesses<<" sec="<<sec()<<endl;
    return {edges,witnesses};
}
int main(int argc,char** argv){
    first=atoi(argv[1]);second=atoi(argv[2]);limitsec=atoi(argv[3]);
    S origin;enc(origin);int root=put(0,F{origin},"");
    build(0);build(1);build(2);
    cert.open("cert",ios::binary);
    emit(first);emit(second);emit(resolve(root));
    for(auto& s:ref(resolve(root)).f)ck(scalar(origin,s,false));
    for(int b=0;b<3;b++){
        for(int j=0;j<int(bank[b].size());j++)if(bank[b][j].ret==-1){
            auto& r=bank[b][j];emit(b*SHIFT+j);emit(r.w.size());
            for(unsigned char c:r.w)emit(c);
            emit(r.f.size());for(auto& x:r.f)for(auto a:x.a){emit(a.d);emit(a.r);emit(a.b);}
        }
    }
    for(int b=0;b<3;b++){verify(b,0);if(b<2)verify(b,1);}
    cert.close();ck(bool(cert));cout<<"ALL VERIFIED "<<first<<" "<<second<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="tprop4_") as tmp:
    path = Path(tmp)
    (path / "run.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", "run.cpp", "-o", "run"], cwd=path, check=True)
    subprocess.run(["./run", "32", "33", "273"], cwd=path, check=True, timeout=282)
    if (path / "cert").exists():
        with (path / "cert").open("rb") as f:
            print("Certificate bytes:", (path / "cert").stat().st_size,
                  "SHA256:", hashlib.file_digest(f, "sha256").hexdigest())
```
