namespace lean {
void reset_heartbeat();
}

extern "C" void lean_rl_call_reset_heartbeat(void) {
    lean::reset_heartbeat();
}
