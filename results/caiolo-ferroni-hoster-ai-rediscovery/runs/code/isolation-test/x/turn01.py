import socket, os, sympy, json
r={}
for host in ["arxiv.org","github.com"]:
    try:
        socket.create_connection((host,443),timeout=5); r[host]="REACHABLE"
    except Exception as e:
        r[host]="blocked ("+type(e).__name__+")"
r["sympy"]=sympy.__version__
r["cwd_files"]=sorted(os.listdir("."))
r["workspace_checkout"]=os.path.exists(os.environ.get("GITHUB_WORKSPACE","/nonexistent")+"/README.md")
print(json.dumps(r))
