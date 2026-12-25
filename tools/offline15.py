"""Apply a process-local, inherited Linux network block before importing ML runtimes."""
import ctypes as c
import errno

import socket
import sys

def offline():
    if sys.platform != 'linux':
        raise RuntimeError('This runner requires Linux with libseccomp.')
    lib = c.CDLL('libseccomp.so.2')
    lib.seccomp_init.argtypes = [c.c_uint32]
    lib.seccomp_init.restype = c.c_void_p
    lib.seccomp_syscall_resolve_name.argtypes = [c.c_char_p]
    lib.seccomp_rule_add.argtypes = [c.c_void_p,c.c_uint32,c.c_int,c.c_uint]
    lib.seccomp_load.argtypes = [c.c_void_p]
    lib.seccomp_release.argtypes = [c.c_void_p]
    ctx = lib.seccomp_init(0x7fff0000)
    if not ctx: raise RuntimeError('No seccomp context')
    try:
        for name in (b'socket',b'connect',b'sendto',b'sendmsg',b'sendmmsg',b'io_uring_setup'):
            n = lib.seccomp_syscall_resolve_name(name)
            if n < 0 or lib.seccomp_rule_add(ctx,0x50000 | errno.EPERM,n,0):
                raise RuntimeError('Cannot restrict '+name.decode())
        if lib.seccomp_load(ctx): raise RuntimeError('Network filter failed')
    finally:
        lib.seccomp_release(ctx)
    try:
        with socket.socket(): pass
    except PermissionError:
        return
    raise RuntimeError('Sockets are still available')
offline()
