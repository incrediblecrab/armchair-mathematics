```python
import shutil, subprocess, tempfile
from pathlib import Path

cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P=unsigned __int128;
using Clock=chrono::steady_clock;
using Word=vector<int>;
using Box=array<pair<int,int>,6>;
const P G=[](){P x=0;for(int e=0;e<6;e++)x|=P(32768)<<(16*e);return x;}();
const P Z=G>>1;
vector<array<int,3>> cols;
struct State { P d,q; int r; }; // q = D - 3R at each endpoint
using F=vector<State>;
struct Engine {
    bool strong;
    P repairs[64]={},delta[53][3]={};
    int get[53][3]={};
    Engine(Box b,bool strong):strong(strong){
        for(int r=0;r<64;r++)for(int e=0;e<6;e++){
            int tag=(r>>(2*(e/2)))&3;
            auto [p,q]=b[e];
            repairs[r]+=P(3*(tag==3?p:tag==1?q:0))<<(16*e);
        }
        for(int c=0;c<53;c++)for(int j=0;j<3;j++)for(int e=0;e<6;e++){
            int i=e/2,x=cols[c][i]; auto [p,q]=b[e];
            int v=(abs(x)==2?p:abs(x)==1?q:0)*(x<0?-1:1);
            delta[c][j]+=P(v*(i==j?-2:1))<<(16*e);
            if((x<0 && i==j)||(x>0 && i!=j))
                get[c][j]|=(abs(x)==2?3:1)<<(2*i);
        }
    }
    static bool le(P a,P b){return (((b|G)-a)&G)==G;}
    bool dom(const State &s,const State &t)const{
        return le(s.d,t.d) && (strong?le(s.q,t.q):((s.r&t.r)==t.r));
    }
    F step(const F &f,int c)const{
        F v;
        for(auto s:f)for(int j=0;j<3;j++){
            P d=s.d+delta[c][j];int r=s.r|get[c][j];P q=d-repairs[r];
            if(le(q,Z))v.push_back({d,q,r});
        }
        sort(v.begin(),v.end(),[](auto &s,auto &t){
            if(s.d!=t.d)return s.d<t.d;
            if(s.q!=t.q)return s.q<t.q;
            return s.r>t.r;
        });
        F a;
        for(auto s:v){
            bool ok=true;
            for(auto &t:a)if(dom(t,s)){ok=false;break;}
            if(ok)a.push_back(s);
        }
        return a;
    }
    bool covers(const F &s,const F &t)const{
        for(auto &y:t){
            bool ok=false;
            for(auto &x:s)if(dom(x,y)){ok=true;break;}
            if(!ok)return false;
        }
        return true;
    }
};
struct Result {vector<Word> words;bool closed;};
void printword(const Word &w){
    for(auto c:w)cout<<" ("<<cols[c][0]<<","<<cols[c][1]<<","<<cols[c][2]<<")";
}
Result run(string name,Box b,bool strong,const vector<Word>&seeds,int secs,int cap=4000){
    Engine e(b,strong);
    vector<F> fs;vector<Word> ws;int skipped=0,edges=0,added=0,maxstates=0;
    for(auto w:seeds){
        F f={{Z,Z,0}};
        for(auto c:w)f=e.step(f,c);
        if(f.empty()){skipped++;continue;}
        fs.push_back(move(f));ws.push_back(w);
    }
    auto start=Clock::now();
    string status="closed";size_t i=0;
    for(;i<ws.size();i++){
        for(int c=0;c<53;c++){
            if(chrono::duration<double>(Clock::now()-start).count()>secs){
                status="time cap";goto finish;
            }
            if(ws[i].size()>=30){status="depth cap";goto finish;}
            edges++;auto s=e.step(fs[i],c);
            maxstates=max(maxstates,(int)s.size());
            bool ok=false;
            for(auto &t:fs)if(e.covers(s,t)){ok=true;break;}
            if(ok)continue;
            auto w=ws[i];w.push_back(c);
            if(s.empty()){cout<<name<<" empty uniform word:";printword(w);cout<<endl;
                status="empty uniform frontier";goto finish;}
            if((int)ws.size()>=cap){status="reference cap";goto finish;}
            ws.push_back(move(w));fs.push_back(move(s));added++;
        }
    }
    finish:
    vector<int> depths(31);for(auto &w:ws)depths[w.size()]++;
    cout<<name<<": "<<status<<"; refs="<<ws.size()<<"; added="<<added
        <<"; skipped="<<skipped<<"; parents="<<i<<"; edges="<<edges
        <<"; max successor size="<<maxstates<<"; depths=";
    for(int k:depths)if(k)cout<<" "<<k;
    cout<<"; seconds="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    return {move(ws),status=="closed"};
}
Box cube(pair<int,int> a,pair<int,int> b){return {a,b,a,b,a,b};}
int main(){
    for(int sg:{1,-1})for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)
        if(sg==1||a+b+c)cols.push_back({sg*a,sg*b,sg*c});
    vector<Word> root={Word{}};
    auto base=run("base 3/2",cube({3,2},{3,2}),false,root,20);
    if(!base.closed||base.words.size()!=201)return 1;
    auto all=cube({1,1},{1,0});
    auto whole=run("whole, stronger dominance",all,true,base.words,65);
    if(whole.closed)return 0;
    auto mid=run("[4/3,5/3], original dominance",cube({4,3},{5,3}),false,base.words,30);
    auto lo=run("[1,2], stronger dominance",cube({1,1},{2,1}),true,base.words,45);
    auto hi=run("[2,infinity), stronger dominance",cube({2,1},{1,0}),true,base.words,45);
    Box mixed={{{1,1},{2,1},{1,1},{2,1},{2,1},{1,0}}};
    run("low low high",mixed,true,base.words,30);
    mixed[2]={2,1};mixed[3]={1,0};
    run("low high high",mixed,true,base.words,30);
}
'''
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if not cc:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d)/"frontier")
        subprocess.run([cc,"-x","c++","-std=c++17","-O3","-o",exe,"-"],
                       input=cpp,text=True,check=True)
        subprocess.run([exe],check=True)
```
