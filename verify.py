"""Run from the unpacked archive with Python 3.10+ and Lean 4.16.0 on PATH."""
from pathlib import Path
import tempfile, subprocess, os, sys, shutil, hashlib
root=Path(__file__).resolve().parent
def run(args,where,env):
    p=subprocess.run(args,cwd=where,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout
def require(condition,reason):
    if not condition: raise SystemExit(reason)
for row in (root/'SHA256SUMS').read_text().splitlines():
    digest,filename=row.split('  ',1)
    require(hashlib.sha256((root/filename).read_bytes()).hexdigest()==digest,'Changed file: '+filename)
with tempfile.TemporaryDirectory() as temp:
    wd=Path(temp)
    env=dict(os.environ,LEAN_PATH=str(wd))
    env.pop('PYTHONOPTIMIZE',None)
    for file in [*root.glob('Grid3*.lean'),*root.glob('grid3*.py')]:
        shutil.copyfile(file,wd/file.name)
    log=run(['lean','--version'],wd,env)
    require('version 4.16.0,' in log,log)
    for name in ('Grid3Lower','Grid3Density','Grid3Audit','Grid3Walk'):
        print('Checking',name,flush=True)
        log+=run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],wd,env)
    rows=log.splitlines()[1:]
    require(len(rows)==219 and len(set(rows))==219 and 'sorryAx' not in log,'Unexpected theorem output')
    require(rows==(root/'lean_replay.txt').read_text().splitlines()[1:],'Lean log differs from reference')
    for script,reference in [('grid3_audit.py','audit_v6.txt'),('grid3_torus_check.py','torus_log.txt')]:
        result=run([sys.executable,script],wd,env)
        print(result)
        require(result==(root/reference).read_text(),'Python output differs. Inspect the Python version and random sampling.')
    print('PASS: clean Lean build, 219 axiom reports, two Python checks.')
